"""Certified rational coefficients for the single-pivot rounding potential.

Run e.g. python rational_clock.py --clock 17/23 --bits 60.
All reported intervals are proved by the alternating-series remainder.
"""
from argparse import ArgumentParser
from fractions import Fraction as F


def dyadic_bounds(lo, hi, bits):
    """Round the endpoints outwards to multiples of 2**(-bits)."""
    scale = 1 << bits
    return F((lo * scale).__floor__(), scale), F((hi * scale).__ceil__(), scale)


def exp_minus(argument, bits):
    """Enclose exp(-argument) for nonnegative rational argument."""
    if argument < 0 or bits < 1:
        raise ValueError("use a nonnegative time and a positive precision")
    if not argument:
        return F(1), F(1)
    if argument >= bits:
        # e > 2, so exp(-argument) < 2**(-bits).
        return F(0), F(1, 1 << bits)
    levels = max(0, (argument.__ceil__() - 1).bit_length())
    precision = bits + levels + 5
    small_argument = argument / (1 << levels)
    target = F(1, 1 << (precision + 2))
    value = term = F(1)
    k = 0
    while True:
        k += 1
        term *= -small_argument / k
        previous = value
        value += term
        # The reduced argument is at most one.
        if abs(term) <= target:
            lo, hi = sorted((previous, value))
            lo, hi = dyadic_bounds(max(lo, 0), min(hi, 1), precision)
            # Squaring on [0,1] expands widths by at most two per step.
            for _ in range(levels):
                lo, hi = dyadic_bounds(lo*lo, hi*hi, precision)
            return dyadic_bounds(lo, hi, bits)


def moment(argument, power, bits):
    """Enclose the integral from 0 to 1 of t**power * exp(-argument*t)."""
    if not (0 <= argument <= 1) or power < 0:
        raise ValueError("moment argument must be in [0,1] and power nonnegative")
    target = F(1, 1 << (bits + 2))
    exp_term = F(1)
    value = F(1, power + 1)
    k = 0
    while True:
        k += 1
        exp_term *= -argument / k
        term = exp_term / (power + k + 1)
        previous = value
        value += term
        if abs(term) <= target:
            return dyadic_bounds(*sorted((previous, value)), bits)


def coefficients(clock, bits):
    """Return rational enclosures of K=A-xB, B, P and x, width <= 2**-bits."""
    precision = bits + 8
    lo_x, hi_x = exp_minus(F(clock), precision)
    lo_j0 = moment(hi_x, 0, precision)[0]
    hi_j0 = moment(lo_x, 0, precision)[1]
    lo_j1 = moment(hi_x, 1, precision)[0]
    hi_j1 = moment(lo_x, 1, precision)[1]
    b = (2 * lo_j1, 2 * hi_j1)
    k = (3 - 2 * hi_j0 - hi_x * b[1], 3 - 2 * lo_j0 - lo_x * b[0])
    p = (max(lo_j1, F(1, 8)), min(hi_j1, F(1, 2)))
    result = {"K": k, "B": b, "P": p, "x": (lo_x, hi_x)}
    for lo, hi in result.values():
        if not 0 <= hi - lo <= F(1, 1 << bits):
            raise ArithmeticError("clock enclosure width exceeds the requested tolerance")
    return result


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--clock", type=F, default=F(1))
    p.add_argument("--bits", type=int, default=60)
    options = p.parse_args()
    for label, (lo, hi) in coefficients(options.clock, options.bits).items():
        print(label, lo, hi)

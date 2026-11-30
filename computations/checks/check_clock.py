"""Cross-check certified dyadic enclosures against independent Decimal evaluations."""
import argparse
import json
import random
import time
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path

from rational_clock import coefficients


def dec(r):
    return Decimal(r.numerator) / Decimal(r.denominator)


def moments_decimal(x):
    sums = [Decimal(1), Decimal("0.5")]
    v = Decimal(1)
    k = 0
    while True:
        k += 1
        v *= -x / k
        before = sums[:]
        for p in range(2):
            sums[p] += v / (k + p + 1)
        if sums == before:
            return sums


def check(t, bits):
    bounds = coefficients(t, bits)
    # A fixed extra 90 decimal digits separates reference truncation from the
    # requested binary width. Use the integral moments to avoid cancellation.
    with localcontext() as ctx:
        ctx.prec = bits + 90
        x = (-dec(t)).exp()
        j0, j1 = moments_decimal(x)
        reference = {"x": x, "K": 3 - 2*j0 - 2*x*j1, "B": 2*j1, "P": j1}
        fudge = Decimal(10) ** (-ctx.prec + 7)
        for name, (a, b) in bounds.items():
            assert dec(a)-fudge <= reference[name] <= dec(b)+fudge, (name,t,bits)
            assert b-a <= F(1, 1 << bits)
        assert 0 < bounds["P"][0] <= bounds["P"][1] <= F(1, 2)
        for y in [F(0), F(1, 17), F(1)]:
            lo = bounds["K"][0] + y*bounds["B"][0]
            hi = bounds["K"][1] + y*bounds["B"][1]
            val = reference["K"] + dec(y)*reference["B"]
            assert dec(lo)-fudge <= val <= dec(hi)+fudge, (t,bits,y)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cases", type=int, default=100)
    p.add_argument("--seed", type=int, default=941884)
    p.add_argument("--checkpoint", type=Path)
    a = p.parse_args()
    rng = random.Random(a.seed)
    start = time.monotonic()
    for i in range(a.cases):
        bits = rng.choice((1, 3, 10, 24, 48, 80, 128, 192, 256))
        t = rng.choice((F(0), F(1, 1 << bits), F(bits), F(10**6),
                        F(rng.randrange(10000), rng.randrange(1, 2000)),
                        F(rng.randrange(1 << (bits+1)), 1 << bits),
                        F(bits-1, 2), F(bits)-F(1, 1 << bits)))
        check(t, bits)
    summary = {"status": "complete", "cases": a.cases, "start_seed": a.seed,
               "max_bits": 256, "elapsed_seconds": round(time.monotonic()-start, 3)}
    if a.checkpoint:
        a.checkpoint.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary))

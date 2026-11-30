"""Exact finite symmetric UFL witnesses and a rational bracket for the limit."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def exp_bounds(x, order=42):
    """Bound exp(x) for 0 <= x < order+2 using a geometric tail."""
    assert 0 <= x < order + 2
    term = total = Q(1)
    for k in range(1, order + 1):
        term *= x / k
        total += term
    tail = term * x / (order + 1) / (1 - x / (order + 2))
    return total, total + tail


def endpoint_interval():
    left = Q("1.463055513365548857404470107739")
    right = left + Q(1, 10**30)
    # The defining function (r-1)e^r - 2 is strictly increasing here.
    assert (left - 1) * exp_bounds(left)[1] < 2
    assert (right - 1) * exp_bounds(right)[0] > 2
    return left, right


def scaled_price(r):
    """Compute floor((rho-1)r^2)/r^2, refining certified bounds as needed."""
    left, right = endpoint_interval()
    denominator = r * r
    order = 42
    while ((left - 1) * denominator).__floor__() != ((right - 1) * denominator).__floor__():
        mid = (left + right) / 2
        low, high = exp_bounds(mid, order)
        if (mid - 1) * high < 2:
            left = mid
        elif (mid - 1) * low > 2:
            right = mid
        else:
            order *= 2
    return Q(((left - 1) * denominator).__floor__(), denominator)


def witness(r):
    assert r >= 2
    m = r * r
    c = scaled_price(r)
    assert 0 < c < 2
    open_price = c / r  # relative to the number of clients
    uncovered = Q(1)
    # With r>=2 the improvement from the next opening is nonincreasing.
    for s in range(m):
        next_uncovered = uncovered * Q(max(m - s - r, 0), m - s)
        gain = 2 * (uncovered - next_uncovered)
        if s >= 1 and gain <= open_price:
            break
        uncovered = next_uncovered
    assert uncovered == Q(comb(m - s, r), comb(m, r))
    if r <= 10:
        assert s in range(1, m+1)
        best = min(1 + k*open_price + 2*Q(comb(m-k, r), comb(m, r))
                   for k in range(1, m+1))
        assert best == 1 + s*open_price + 2*uncovered
    return s, (1 + s * open_price + 2 * uncovered) / (1 + c)


def verify_opening_path(r, optimum_count):
    """Check the starting completion, its certificate, and the greedy stopping point."""
    m = r * r
    number_of_clients = comb(m, r)
    fee = scaled_price(r) / r
    uncovered = Q(comb(m-r, r), number_of_clients)
    assert uncovered <= Q(r-1, r) ** r < 1 / exp_bounds(Q(1))[1]
    if r <= 4:
        occupied = set()
        opened = []
        for near in combinations(range(m), r):
            if occupied.isdisjoint(near):
                opened.append(near[0])
                occupied.update(near)
        assert len(opened) == r and len(occupied) == m
        assert sum(set(opened).isdisjoint(near) for near in combinations(range(m), r)) == uncovered * number_of_clients
    # At cardinality s the next opening covers exactly C(m-s-1, r-1) new clients.
    previous_gain = 2 * Q(comb(m-r, r-1), number_of_clients)
    assert previous_gain >= Q(2, r) * Q(r-1, r) ** (r-1) > fee
    s = r
    while s < m:
        next_uncovered = uncovered * Q(max(m-s-r, 0), m-s)
        if 2 * (uncovered - next_uncovered) <= fee:
            break
        uncovered = next_uncovered
        s += 1
    assert s == optimum_count


if __name__ == '__main__':
    a, b = endpoint_interval()
    print('endpoint bracket (exact rationals)', a, b)
    print('r   facilities   optimal openings   integral optimum / LP')
    for r in (2, 3, 4, 8, 16, 32, 64, 128, 256):
        k, ratio = witness(r)
        verify_opening_path(r, k)
        print(f'{r:3d} {r*r:10d} {k:18d} {float(ratio):23.12f}')

"""Direct UFL rounding under an aggregate distance condition.

Uses only the standard library and the adjacent end_to_end.py helpers. Run
python pipage_certificate.py --check for finite exact tests. --input accepts
the same JSON as end_to_end.py. All comparisons and arithmetic are rational.
"""
import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path

import end_to_end as base


@lru_cache(None)
def parameters(m):
    assert m >= 2
    low, high, _ = base.threshold(m + 1)
    # Every number in this inner interval satisfies the displayed root bounds.
    left = high - Q(1, 5*m)
    right = low - Q(1, 10*m)
    gamma = base.dyadic((left + right) / 2, Q(1, 10000*m))
    assert 1 < left <= gamma <= right < m
    dm = (1 - gamma / m)**m
    assert max(gamma, 1 + 2*dm) <= low - Q(1, 10*m)
    return gamma, dm, low


def profiles(distances, y, p):
    """Build rectangular threshold intervals, truncated at the certified caps."""
    certain = [i for i, value in enumerate(p) if value == 1]
    positive = [i for i, value in enumerate(p) if value > 0]
    rows = []
    for row in distances:
        raw_cap = max(row)
        cap = min([max(row[i] for i in positive)] + [row[i] for i in certain])
        order = sorted(range(len(row)), key=lambda i: (row[i], i))
        # Repeated values induce zero-width intervals and need no separate case.
        last, fractional, c_cap = Q(0), Q(0), Q(0)
        intervals = []
        for i in order:
            stop = min(row[i], cap)
            width = stop - last
            c_cap += width * (1 - min(Q(1), fractional))
            intervals.append((width, i))
            last = stop
            if stop == cap:
                break
            fractional += y[i]
        rows.append((intervals, cap, raw_cap, c_cap))
    return rows


def proxy(p, fees, rows):
    objective = base.facility_cost(p, fees)
    for intervals, _, _, _ in rows:
        missed = Q(1)
        for width, index in intervals:
            objective += width * missed
            missed *= 1 - p[index]
    return objective


def integral_subset_expectation(p, fees, distances, caps):
    expectation = Q(0)
    for binary in product((0, 1), repeat=len(fees)):
        mass = prod(value if bit else (1-value) for value, bit in zip(p, binary))
        opened = [i for i, bit in enumerate(binary) if bit]
        value = sum(fees[i] for i in opened)
        value += sum(min([cap] + [row[i] for i in opened]) for row, cap in zip(distances, caps))
        expectation += mass * value
    return expectation


def round_pairwise(start, fees, rows, stats):
    p = list(start)
    while True:
        fractional = [i for i, value in enumerate(p) if 0 < value < 1]
        if len(fractional) < 2:
            break
        i, h = fractional[:2]
        old_i, old_h = p[i], p[h]
        low, high = max(-old_i, old_h - 1), min(1 - old_i, old_h)
        old_total = proxy(p, fees, rows)

        def value(theta):
            p[i], p[h] = old_i + theta, old_h - theta
            return proxy(p, fees, rows)

        left, right = value(low), value(high)
        # Exact chord test, with the initial state at theta=0.
        assert (high * left - low * right) / (high - low) <= old_total
        step = low if left <= right else high
        p[i], p[h] = old_i + step, old_h - step
        stats["pair_moves"] += 1
    if fractional:
        i = fractional[0]
        assert any(value == 1 for value in p)
        p[i] = Q(0)
        without = proxy(p, fees, rows)
        p[i] = Q(1)
        if without <= proxy(p, fees, rows):
            p[i] = Q(0)
        stats["last_coordinates"] += 1
    return [i for i, value in enumerate(p) if value == 1]


def certify(fees, distances, y, stats, enumerate_proxy=False):
    m = len(fees)
    if not distances:
        return {"opened": [], "cost": Q(0), "endpoint_certified": True}
    x_near = base.nearest_assignment(y, distances)
    cn = base.connection_cost(x_near, distances)
    f = base.facility_cost(y, fees)
    if m == 1:
        return {"opened": [0], "cost": f+cn, "endpoint_certified": True}
    gamma, dm, root_low = parameters(m)
    p = [min(Q(1), gamma * yi) for yi in y]
    assert sum(p) >= 1
    rows = profiles(distances, y, p)
    capped = sum(row[3] for row in rows)
    caps = [row[1] for row in rows]
    assert capped <= cn
    initial = proxy(p, fees, rows)
    if enumerate_proxy:
        assert initial == integral_subset_expectation(p, fees, distances, caps)
        stats["enumerated_subsets"] += 2**m
    analytic_bound = gamma*f + (1-dm)*capped + dm*sum(caps)
    assert initial <= analytic_bound
    opened = round_pairwise(p, fees, rows, stats)
    assert opened
    cost = sum(base.integral_cost(opened, fees, distances))
    assert cost == proxy([Q(i in opened) for i in range(m)], fees, rows) <= initial
    threshold = (root_low - Q(1, 10*m)) * (f + cn)
    global_ok = sum(row[2] for row in rows) <= 3*cn
    capped_ok = sum(caps) <= 3*cn
    if global_ok or capped_ok:
        assert initial <= threshold
    stats["instances"] += 1
    stats["raw_condition"] += global_ok
    stats["capped_condition"] += capped_ok
    stats["direct_proxy_certificates"] += initial <= threshold
    return dict(opened=opened, cost=cost, opening_reference=f, near_connection=cn,
                all_maxima=sum(row[2] for row in rows), capped_maxima=sum(caps),
                truncated_near_cost=capped, gamma=gamma, miss_coefficient=dm,
                integral_proxy=initial, aggregate_condition=global_ok, capped_condition=capped_ok,
                direct_proxy_certified=initial <= threshold, endpoint_certified=cost <= threshold)


def checks():
    stats = Counter()
    for m in list(range(2, 65)) + [127, 256, 511, 1024]:
        parameters(m)
        stats["finite_coefficients"] += 1
    # Exact finite calculations for all listed fees and opening vectors.
    for distances in (
            [[1,1,3], [1,3,1], [3,1,1]],
            [[0,2,2], [2,0,2], [5,5,5]],
            [[0,100,101], [1,99,100], [100,0,1]],
            [[100,0,1], [101,1,0]],
            [[1,1,1], [1,1,1]], [[0,0,0], [0,0,0]]):
        for fees in product((0, 2, 5), repeat=3):
            for y in ((Q(1,2),)*3, (Q(1),Q(0),Q(0)), (Q(0),Q(1,2),Q(1,2)),
                      (Q(1,4),Q(3,4),Q(0)), (Q(1,100), Q(3,5), Q(2,5))):
                certify(fees, distances, y, stats, enumerate_proxy=True)
    assert stats["capped_condition"] > stats["raw_condition"]
    assert stats["direct_proxy_certificates"] >= stats["capped_condition"]
    return dict(stats)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--input", type=Path)
    args = parser.parse_args()
    if args.input:
        inputs = [json.loads(args.input.read_text(encoding="utf-8-sig"), parse_float=str)]
    else:
        inputs = [next(base.examples()),
                  base.line("raw condition fails; support cap succeeds",
                            [0,100,101], [100,101], [8,1,1], [0,"1/2","1/2"])]
    results = []
    for data in inputs:
        fees, _, distances, y, _, lp = base.from_json(data)
        result = certify(fees, distances, y, Counter())
        result.update(name=data.get("name"), exact_small_lp=lp)
        results.append(result)
    output = {"examples": results}
    if args.check:
        output["exact_checks"] = checks()
    print(json.dumps(output, default=str, indent=2))


if __name__ == "__main__":
    main()

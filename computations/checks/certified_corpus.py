"""Proof-parameter rounding on heterogeneous fractional LP optima with exact dual certificates."""
import argparse
import json
import random
import time
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

import compressed_endpoint as algorithm
import end_to_end as reference


def build(seed):
    rng = random.Random(seed)
    m = rng.randrange(5, 10)
    if seed % 3 == 0:
        denominator = rng.randrange(3, 6)
        masses = [1, 1, denominator - 1] + [rng.randrange(1, denominator) for _ in range(m-3)]
    else:
        denominator = rng.randrange(2, min(m, 5))
        masses = [1] * m
    y = [Q(w, denominator) for w in masses]
    subsets = [s for size in range(1, m+1) for s in combinations(range(m), size)
               if sum(masses[i] for i in s) == denominator]
    assert subsets
    n = rng.randrange(4, min(32, 3*len(subsets)) + 1) if len(subsets) >= 2 else 4
    client_sets = rng.choices(subsets, k=n)
    if seed % 13 == 0 and len(subsets) <= 50:
        client_sets = subsets
    fees = [Q(0)] * m
    dual = []
    rows = []
    for subset in client_sets:
        # The resulting customer-to-site distances extend to a metric: site distances
        # are two, each customer has minimum distance at least one and spread at most two.
        offset = Q(rng.randrange(5), 16) if seed % 2 else Q(0)
        gap = Q(rng.randrange(1, 9), 4) if seed % 5 else Q(2)
        bid = gap * Q(rng.randrange(1, 17), 16)
        rows.append([1 + offset + (0 if i in subset else gap) for i in range(m)])
        dual.append(1 + offset + bid)
        for i in subset:
            fees[i] += bid
    site = [[0 if i == k else 2 for k in range(m)] for i in range(m)]
    data = dict(name=f"certified fractional corpus {seed}", opening_cost=fees, site_distance=site,
                client_distance=rows, y=y)
    x = reference.nearest_assignment(y, rows)
    primal = reference.facility_cost(y, fees) + reference.connection_cost(x, rows)
    # Natural LP dual after eliminating edge variables: sum_j (alpha_j-d_ij)_+ <= f_i.
    for i, fee in enumerate(fees):
        assert sum(max(0, a - d[i]) for a, d in zip(dual, rows)) == fee
    assert primal == sum(dual)
    return data, primal


def integer_optimum(data):
    fees = data["opening_cost"]
    rows = data["client_distance"]
    # Each client has one distance on its incident subset and one off the subset.
    baseline = sum(min(row) for row in rows)
    gaps = [(sum(1 << i for i, d in enumerate(row) if d == min(row)), max(row)-min(row))
            for row in rows]
    fees_by_mask = [Q(0)]
    best = None
    for mask in range(1, 1 << len(fees)):
        last_bit = mask & -mask
        cost = fees_by_mask[mask-last_bit] + fees[last_bit.bit_length()-1]
        fees_by_mask.append(cost)
        total = baseline + cost + sum(gap for subset, gap in gaps if not mask & subset)
        best = total if best is None else min(best, total)
    return best


def check(seed, budget, stats, maxima):
    data, lp = build(seed)
    opt = integer_optimum(data)
    assert lp <= opt
    m = len(data["y"])
    result = algorithm.run_case(data, "theorem", budget, 2)
    ratio = result["cost"] / lp
    assert result["cost"] >= opt
    certified = result["weak_bound_verified_by_rational_inequality"]
    root_lower, root_upper = endpoint_bounds(m)
    margin = Q(1, 200*(m+1))
    if certified:
        assert ratio <= root_lower - margin
    stats["cases"] += 1
    stats["proved_fractional_optimum"] += int(opt > lp)
    stats["unequal_opening_costs"] += int(len(set(data["opening_cost"])) > 1)
    stats["unequal_fractional_openings"] += int(len(set(data["y"])) > 1)
    stats["weighted_base_certified"] += int(certified)
    stats["direct_endpoint_certified"] += int(ratio <= root_lower-margin)
    stats["partial_above_endpoint"] += int(ratio > root_upper-margin)
    stats["physical_rounds"] += result["actual_steps"]
    stats["non_idle_pivots"] += sum(event.get("pivot") is not None for event in result["steps"])
    stats["positive_greedy_additions"] += len(result["greedy_additions"])
    for key, value in [("integrality_gap", opt/lp), ("output_over_lp", ratio),
                       ("output_over_optimum", result["cost"]/opt)]:
        if key not in maxima or value > maxima[key][0]:
            maxima[key] = (value, seed)


def endpoint_bounds(m, cache={}):
    if m not in cache:
        lo, hi, _ = reference.threshold(m+1)
        cache[m] = (lo, hi)
    return cache[m]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=int, default=8)
    parser.add_argument("--seconds", type=float, default=0)
    parser.add_argument("--seed", type=int, default=10280000)
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    if args.steps < 2 or args.cases <= 0 or args.seconds < 0:
        parser.error("Use at least two steps, a positive case count and a nonnegative time budget")
    start = time.monotonic()
    last_report = start
    stats = Counter()
    maxima = {}

    def report(status):
        item = dict(status=status, initial_seed=args.seed, final_seed=args.seed+stats["cases"]-1,
                    elapsed_seconds=round(time.monotonic()-start, 3), step_budget=args.steps,
                    counts=dict(stats), extremal_ratios={k:[str(v), seed] for k,(v,seed) in maxima.items()})
        if args.record:
            # Readers of a running verification can read a complete line from this append-only ledger.
            with args.record.open("a", encoding="utf-8") as stream:
                stream.write(json.dumps(item) + "\n")
        if status != "running":
            print(json.dumps(item, ensure_ascii=False, indent=2))

    while True:
        check(args.seed + stats["cases"], args.steps, stats, maxima)
        now = time.monotonic()
        if (args.seconds and now-start >= args.seconds) or (not args.seconds and stats["cases"] >= args.cases):
            break
        if now - last_report >= 180:
            report("running")
            last_report = now
    report("complete")


if __name__ == "__main__":
    main()

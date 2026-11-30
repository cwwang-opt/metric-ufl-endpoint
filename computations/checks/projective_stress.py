"""Proof-grid UFL integration test on prime-order finite projective planes.

Run: python work/transfer/projective_stress.py --q 2 3 5 --output work/transfer/projective_observed.json
The original grouped rounding implementation is imported without modification.
"""
import argparse
import json
import math
import time
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

import compressed_endpoint as rounding
import end_to_end as base


def plane(q):
    if q < 2 or any(q % d == 0 for d in range(2, math.isqrt(q) + 1)):
        raise ValueError("The affine-coordinate construction requires prime q.")
    n = q*q + q + 1
    infinity = q*q
    lines = [
        frozenset(x*q + (slope*x + offset) % q for x in range(q)) | {infinity + slope}
        for slope in range(q) for offset in range(q)
    ]
    lines.extend(frozenset(x*q + y for y in range(q)) | {infinity + q} for x in range(q))
    lines.append(frozenset(range(infinity, n)))
    assert len(lines) == n and all(len(line) == q+1 for line in lines)
    assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
    assert all(sum(i in l and j in l for l in lines) == 1 for i, j in combinations(range(n), 2))
    return lines


def instance(q):
    lines = plane(q)
    n = len(lines)
    # Distinct binary perturbations make site fees distinct: incident line index sets differ.
    tiny = Q(1, 1000 * n * (q+1))
    t = [tiny * (1 + Q(2**j, 2**(n+1)*(q+1))) for j in range(n)]
    alpha = [1 + v for v in t]
    f = [sum(t[j] for j, line in enumerate(lines) if i in line) for i in range(n)]
    distances = [[Q(1 if i in line else 3) for i in range(n)] for line in lines]
    site = [[Q(0 if i == j else 2) for j in range(n)] for i in range(n)]
    y = [Q(1, q+1)] * n
    F, C = sum(f) / (q+1), Q(n)
    x = [[y[i] if i in line else Q(0) for i in range(n)] for line in lines]
    assert all(sum(row) == 1 and all(0 <= v <= y[i] for i, v in enumerate(row)) for row in x)
    assert F == base.facility_cost(y, f) and C == base.connection_cost(x, distances)
    assert F + C == sum(alpha)
    assert all(sum(max(0, a-row[i]) for a, row in zip(alpha, distances)) == fee
               for i, fee in enumerate(f))
    assert len(set(f)) == n and 0 < min(f) and (q+1) * max(f) < (q+2) * min(f)
    return lines, f, site, distances, y, F, C


def integer_optimum(q, lines, f):
    # Nonblocking sets have cost >=n+2. Every blocking set has >=q+1 points.
    # A blocking set of q+1 points must itself be a line: choose two points in
    # the set; if their line has an external point, its pencil of q+1 lines
    # cannot hit all q+1 lines using the q+1 points, two already on one line.
    # A larger blocking set costs >(q+1)*max(f) by the verified fee spread.
    n = len(lines)
    fee, cheapest = min((sum(f[i] for i in line), sorted(line)) for line in lines)
    assert fee < 2
    exact = n + fee
    if q <= 3:
        masks = [sum(1 << i for i in line) for line in lines]
        fee_by_mask = [Q(0)] * (1 << n)
        brute = None
        for mask in range(1, 1 << n):
            bit = mask & -mask
            fee_by_mask[mask] = fee_by_mask[mask-bit] + f[bit.bit_length()-1]
            cost = n + 2 * sum(mask & line == 0 for line in masks) + fee_by_mask[mask]
            if brute is None or cost < brute:
                brute = cost
        assert brute == exact
    return exact, cheapest


def stress(q, max_steps):
    started = time.monotonic()
    lines, fees, sites, distances, y, F, C = instance(q)
    n = len(lines)
    opt, opt_sites = integer_optimum(q, lines, fees)
    assert opt > F + C
    params = base.settings(n, "theorem", 1, max_steps)
    grid = params["grid"]
    rho_lower, _, scale = base.threshold(n+1)
    eta = Q(1, 1000*(n+1))
    precision = min(Q(1, 10**9), params["coefficient_error"])
    exp_l, exp_h = base.exp_bounds(Q(1), precision)
    opening = (1+eta) * scale * F
    target_lower = opening + (1 + 2/exp_h + eta) * C
    target_upper = opening + (1 + 2/exp_l + eta) * C
    weights = [scale*f for f in fees]
    blocks, radii, costs = rounding.initial_blocks(y, distances, params)
    assert sum(costs) == C and set(radii) == {1}
    # At most 1+kq lines meet k>=1 points, by adding the points in order.
    # Thus every k-site outcome has the following lower bound on weighted cost.
    impossible_sizes = []
    for k in range(1, n+1):
        bound = C + 2*max(0, n-1-k*q) + k*min(weights)
        if bound > target_upper:
            impossible_sizes.append(k)
    rows = []
    previous = None
    for r in range(max_steps+1):
        candidate = rounding.complete(blocks, distances, radii, weights, grid)
        raw_open, raw_connect = base.integral_cost(candidate, fees, distances)
        assert raw_connect == n + 2 * sum(not (line & candidate) for line in lines)
        weighted = scale * raw_open + raw_connect
        verified = weighted <= target_lower
        if not verified and weighted <= target_upper:
            raise AssertionError("Increase e-interval precision to decide strict failure")
        row = dict(step=r, open_sites=sorted(candidate), open_cost=raw_open,
                   connection_cost=raw_connect, total_cost=raw_open+raw_connect,
                   weighted_cost=weighted, weak_bound_proved=verified,
                   strict_failure_proved=weighted>target_upper)
        if previous is not None:
            row["pivot_site"] = previous["pivot"]
            row["physical_bits_fixed"] = previous["bits_fixed"]
            row["candidate_pivot_classes"] = previous["candidate_pivots"]
        rows.append(row)
        print(f"q={q} step={r} pivot={row.get('pivot_site')} opened={len(candidate)} "
              f"weighted={float(weighted):.9f} target={float(target_lower):.9f} "
              f"certified={verified} elapsed={time.monotonic()-started:.2f}s", flush=True)
        if verified or r == max_steps:
            break
        blocks, previous = rounding.one_step(blocks, radii, weights, sites, distances, params, r, None)
    result = dict(q=q, facilities=n, clients=n, fractions_per_incident_edge=Q(1,q+1),
                  distinct_fees=len(set(fees)), min_fee=min(fees), max_fee=max(fees),
                  fractional_facility_cost=F, fractional_connection_cost=C, exact_lp=F+C,
                  exact_ip=opt, optimal_sites=opt_sites, brute_force_optimum_checked=q <= 3,
                  theorem_grid=grid, nominal_rounds=params["rounds"], step_size=params["step"],
                  scale=scale, target_interval=[target_lower,target_upper],
                  eta=eta, impossible_opening_sizes=impossible_sizes,
                  first_weak_certificate=r if verified else None, history=rows)
    if verified:
        final, free, events = base.augment(candidate, fees, distances, scale, F, C)
        actual = sum(base.integral_cost(final, fees, distances))
        assert opt <= actual <= (rho_lower-Q(1,200*(n+1))) * (F+C)
        result.update(returned_sites=sorted(final), free_openings=free,
                      augmentations=events, returned_cost=actual,
                      exact_output_over_lp=actual/(F+C), exact_output_over_opt=actual/opt)
    result["wall_seconds"] = round(time.monotonic()-started,3)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--q", type=int, nargs="+", default=[2,3,5])
    p.add_argument("--steps", type=int, default=12)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    if a.steps < 0:
        p.error("Steps must be nonnegative")
    results = []
    for q in a.q:
        results.append(stress(q, a.steps))
        payload = dict(family="Prime projective planes, distinct positive fees", runs=results)
        a.output.write_text(json.dumps(payload, indent=2, default=str) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()

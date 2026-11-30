"""Group-compressed implementation of single-pivot UFL rounding.

Requires the adjacent end_to_end.py. Only the Python standard library is used.
Default: run the actual proof grid and test the weak-rounding bound after two
pivot opportunities. --check performs a small-grid cross-check with the
independent per-copy implementation and enumerates binary outcomes.

Each active block stores its facility, the clients for which its original
copies are still virtually alive, and its integer multiplicity. Erased and
reset copies never become alive again. The per-target eraser marginal exactly
matches end_to_end.py for the canonical group/block/copy order used here.
"""
import argparse
import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import end_to_end as base


@dataclass(frozen=True)
class Block:
    site: int
    members: int
    count: int


@dataclass(frozen=True)
class Pivot:
    block: int
    start: int
    stop: int
    erasure: tuple


def dyadic_power_interval(base_value, exponent, required_width):
    """Outward binary powering on [0,1] with certified absolute error."""
    assert 0 <= base_value <= 1 and exponent >= 0 and required_width > 0
    if exponent == 0:
        return Q(1), Q(1)
    denominator = 1
    while Q(3 * exponent, denominator) > required_width:
        denominator *= 2

    def round_out(low, high):
        return (Q((low * denominator).__floor__(), denominator),
                Q(base.ceiling(high * denominator), denominator))

    def multiply(left, right):
        return round_out(left[0] * right[0], left[1] * right[1])

    value = round_out(base_value, base_value)
    result = Q(1), Q(1)
    bits = exponent
    while bits:
        if bits % 2:
            result = multiply(result, value)
        bits //= 2
        if bits:
            value = multiply(value, value)
    # An expression with e leaves has width <= (3e-2)/denominator.
    assert result[1] - result[0] <= required_width
    return result


def initial_blocks(y, distances, params):
    grid, trim = params["grid"], params["trim"]
    m = len(y)
    counts = [0 if value < trim / m else
              base.ceiling(grid * min(Q(1), value / (1 - trim))) for value in y]
    prefixes = [[0] * m for _ in distances]
    radii, costs = [], []
    for j, row in enumerate(distances):
        needed = grid
        for site in sorted(range(m), key=lambda i: (row[i], i)):
            take = min(needed, counts[site])
            prefixes[j][site] = take
            needed -= take
        assert needed == 0
        radii.append(max(row[i] for i in range(m) if prefixes[j][i]))
        costs.append(sum(Q(k, grid) * d for k, d in zip(prefixes[j], row)))
    blocks = []
    for site, count in enumerate(counts):
        cuts = sorted({0, count} | {row[site] for row in prefixes})
        for start, stop in zip(cuts, cuts[1:]):
            members = sum(1 << j for j, row in enumerate(prefixes) if stop <= row[site])
            blocks.append(Block(site, members, stop - start))
    return blocks, radii, costs


def grouped_pivots(blocks, site_distances, grid, taper):
    """Split source blocks only where a colocated target's quota cuts them."""
    m = len(site_distances)
    boundaries = [{0, block.count} for block in blocks]
    selection = {}
    for target in sorted({block.site for block in blocks}):
        dist = site_distances[target]
        colocated = [i for i, src in enumerate(blocks) if dist[src.site] == 0]
        if sum(blocks[i].count for i in colocated) >= grid:
            quota = [0] * len(blocks)
            needed = grid
            for i in sorted(colocated, key=lambda i: (blocks[i].site != target, i)):
                quota[i] = min(needed, blocks[i].count)
                needed -= quota[i]
                boundaries[i].add(quota[i])
            assert needed == 0
            selection[target] = ("quota", quota)
            continue

        positive = {dist[block.site] for block in blocks if dist[block.site] > 0}
        knots = sorted({Q(0)} | {(1 - taper) / d for d in positive}
                       | {1 / d for d in positive})

        def probabilities(inverse):
            return [min(Q(1), max(Q(0), (1 - dist[b.site] * inverse) / taper))
                    for b in blocks]

        def mass(inverse):
            return sum(p * b.count for p, b in zip(probabilities(inverse), blocks))

        for low, high in reversed(list(zip(knots, knots[1:]))):
            upper, lower = mass(low), mass(high)
            if upper >= grid >= lower and upper > lower:
                inverse = low + (high - low) * (upper - grid) / (upper - lower)
                assert inverse > 0
                selection[target] = ("probability", probabilities(inverse))
                break
        else:
            raise AssertionError("No feasible taper radius")

    for src, cuts in enumerate(boundaries):
        cuts = sorted(cuts)
        for start, stop in zip(cuts, cuts[1:]):
            erasure = [Q(0)] * m
            for target, (mode, values) in selection.items():
                p = Q(stop <= values[src]) if mode == "quota" else values[src]
                erasure[target] = p
            assert erasure[blocks[src].site] == 1
            yield Pivot(src, start, stop, tuple(erasure))


def site_counts(blocks):
    sizes = Counter()
    for block in blocks:
        sizes[block.site] += block.count
    return sizes


def caps_for(blocks, distances, radii, grid):
    integral = {i for i, size in site_counts(blocks).items() if size == grid}
    return [min([5 * radius] + [row[i] for i in integral])
            for radius, row in zip(radii, distances)]


def retained_members(blocks, pivot, distances, old_k, old_b, grid):
    if pivot is None:
        return [block.members for block in blocks]
    source = blocks[pivot.block]
    valid = [-1] * len(blocks)
    for j, row in enumerate(distances):
        if not source.members & (1 << j):
            continue
        y = Q(sum(b.count for b in blocks if b.members & (1 << j)), grid)
        a = old_k + old_b * y
        for i, block in enumerate(blocks):
            if a * row[block.site] >= row[source.site]:
                valid[i] &= ~(1 << j)
    return [b.members & keep for b, keep in zip(blocks, valid)]


def forecast(blocks, memberships, means, variances, weights, distances, caps,
             radii, grid, k, b, tail, reset_site):
    """Conditional mean of the proxy; means and variances concern counts."""
    g = Q(1, grid)
    result = sum(g * w * weights[block.site] for block, w in zip(blocks, means))
    if reset_site is not None:
        result += weights[reset_site]
    for j, row in enumerate(distances):
        ey = ev = covariance = Q(0)
        for block, mask, mean, variance in zip(blocks, memberships, means, variances):
            if mask & (1 << j):
                d = row[block.site]
                ey += g * mean
                ev += g * mean * d
                covariance += g * g * variance * d
        result += (k + b * ey) * ev + b * covariance + (1 - ey) * caps[j] + 5 * radii[j] * tail * ey
    return result


def fix_counts(blocks, probs, means, variances, evaluate):
    """Minimize a quadratic over the integer support of each binomial count."""
    current = evaluate(means, variances)
    chosen = []
    fixed_classes = 0
    fixed_bits = 0
    for i, (block, p) in enumerate(zip(blocks, probs)):
        n = block.count
        if p == 0 or p == 1:
            chosen.append(int(n * p))
            continue
        mean, variance = means[i], variances[i]
        variances[i] = Q(0)

        def value(v):
            means[i] = Q(v)
            return evaluate(means, variances)

        f0, f1 = value(0), value(1)
        quad = Q(0) if n == 1 else (value(2) - 2 * f1 + f0) / 2
        linear = f1 - f0 - quad
        assert quad >= 0
        assert f0 + linear * mean + quad * (mean * mean + variance) == current
        candidates = {0, n}
        if quad:
            center = -linear / (2 * quad)
            candidates.update(min(n, max(0, v)) for v in (center.__floor__(), base.ceiling(center)))
        count = min(candidates, key=lambda v: (quad * v * v + linear * v, v))
        next_value = value(count)
        assert next_value <= current
        current = next_value
        chosen.append(count)
        fixed_classes += 1
        fixed_bits += n
    return chosen, current, fixed_classes, fixed_bits


def one_step(blocks, radii, weights, site, distances, params, r, check):
    grid, s, T = params["grid"], params["step"], params["rounds"]
    kappa, zeta = params["coefficient_error"], params["taper_error"]
    old_k, old_b, taper = base.clock_coefficients(r * s, min(kappa / 4, zeta))
    new_k, new_b, _ = base.clock_coefficients((r + 1) * s, min(kappa / 4, zeta))
    # Use a stricter coefficient approximation. Tail error <= kappa/(10 grid)
    # contributes < kappa J0/2, leaving the paper's 2*kappa J0 proxy budget.
    tail_interval = dyadic_power_interval(1 - s, T - r - 1, kappa / (10 * grid))
    tail = sum(tail_interval) / 2
    caps = caps_for(blocks, distances, radii, grid)
    initial_prob = 1 - s * Q(sum(b.count for b in blocks), grid)
    assert initial_prob >= 0
    pivots = list(grouped_pivots(blocks, site, grid, taper))
    assert all(sum((p.stop - p.start) * p.erasure[g] for p in pivots) == grid
               for g in {b.site for b in blocks})
    options = []
    expected = Q(0)
    for pivot in [None] + pivots:
        if pivot is None:
            probability = initial_prob
            if not probability:
                continue
            reset = None
            next_caps = caps
            probs = [Q(1)] * len(blocks)
        else:
            probability = s * Q(pivot.stop - pivot.start, grid)
            reset = blocks[pivot.block].site
            next_caps = [min(cap, row[reset]) for cap, row in zip(caps, distances)]
            probs = [1 - pivot.erasure[b.site] for b in blocks]
        masks = retained_members(blocks, pivot, distances, old_k, old_b, grid)
        means = [b.count * p for b, p in zip(blocks, probs)]
        variances = [b.count * p * (1 - p) for b, p in zip(blocks, probs)]
        args = (weights, distances, next_caps, radii, grid, new_k, new_b, tail, reset)
        score = forecast(blocks, masks, means, variances, *args)
        options.append((score, pivot, reset, masks, probs, means, variances, args))
        expected += probability * score
        if check is not None:
            cross_check(check, pivot, blocks, masks, probs, score, site, *args, taper=taper)
    score, pivot, reset, masks, probs, means, variances, args = min(options, key=lambda o: o[0])
    assert score <= expected
    if pivot is None:
        return blocks, dict(pivot=None, classes_fixed=0, bits_fixed=0,
                            candidate_pivots=len(pivots), tail_width=tail_interval[1] - tail_interval[0])
    counts, fixed_score, classes_fixed, bits_fixed = fix_counts(
        blocks, probs, means, variances,
        lambda mu, var: forecast(blocks, masks, mu, var, *args))
    assert fixed_score <= score
    after = Counter()
    for block, mask, count in zip(blocks, masks, counts):
        if count:
            assert block.site != reset
            after[block.site, mask] += count
    after[reset, 0] = grid
    result = [Block(g, mask, count) for (g, mask), count in sorted(after.items())]
    assert len(result) <= len(blocks)
    return result, dict(pivot=reset, classes_fixed=classes_fixed, bits_fixed=bits_fixed,
                        candidate_pivots=len(pivots), tail_width=tail_interval[1] - tail_interval[0])


def cross_check(stats, pivot, blocks, masks, probs, grouped_score, sites, weights,
                distances, caps, radii, grid, k, b, tail, reset, taper):
    """Compare graph, proxy forecast and binary outcomes on an explicit grid."""
    class_for = [i for i, block in enumerate(blocks) for _ in range(block.count)]
    active = [(j, blocks[i].site) for j, i in enumerate(class_for)]
    eligible = [[j for j, i in enumerate(class_for) if masks[i] & (1 << client)]
                for client in range(len(distances))]
    individual = [probs[i] for i in class_for]
    args = (eligible, active, weights, distances, caps, radii, grid, k, b, tail, reset)
    if pivot is not None:
        columns = base.taper_columns(active, sites, grid, taper)
        offset = class_for.index(pivot.block)
        for h in range(offset + pivot.start, offset + pivot.stop):
            assert individual == [1 - col[h] for col in columns]
            stats["expanded_pivot_rows"] += 1
    assert grouped_score == base.forecast(individual, *args)
    stats["forecast_comparisons"] += 1
    free = [i for i, p in enumerate(individual) if 0 < p < 1]
    if len(free) > 12:
        return
    expectation = Q(0)
    total = Q(0)
    for bits in product((0, 1), repeat=len(free)):
        outcome = list(individual)
        mass = Q(1)
        for i, bit in zip(free, bits):
            mass *= individual[i] if bit else (1 - individual[i])
            outcome[i] = Q(bit)
        realized = sum(Q(bit, grid) * weights[g] for bit, (_, g) in zip(outcome, active))
        if reset is not None:
            realized += weights[reset]
        for client, allowed in enumerate(eligible):
            kept = [i for i in allowed if outcome[i]]
            y = Q(len(kept), grid)
            v = Q(sum(distances[client][active[i][1]] for i in kept), grid)
            realized += (k + b * y) * v + (1 - y) * caps[client] + 5 * radii[client] * tail * y
        expectation += mass * realized
        total += mass
        stats["binary_leaves"] += 1
    assert total == 1 and expectation == grouped_score


def complete(blocks, distances, radii, weights, grid):
    sizes = site_counts(blocks)
    integral = {g for g, c in sizes.items() if c == grid}
    opened = set(integral)
    occupied = set()
    for j in sorted(range(len(radii)), key=radii.__getitem__):
        row, radius = distances[j], radii[j]
        if any(row[g] <= 5 * radius for g in integral):
            continue
        ball = {g for g in sizes if row[g] <= radius}
        assert sum(sizes[g] for g in ball) >= grid and not (integral & ball)
        if not (ball & occupied):
            opened.add(min(ball, key=lambda g: (weights[g], g)))
            occupied.update(ball)
    assert sum(weights[g] for g in opened) <= Q(sum(weights[g] * c for g, c in sizes.items()), grid)
    assert all(min(row[g] for g in opened) <= cap
               for row, cap in zip(distances, caps_for(blocks, distances, radii, grid)))
    return opened


def run_case(data, mode, max_steps, minimum_steps, diagnostic_grid=4, checks=None):
    fees, site, dist, y, x, lp = base.from_json(data)
    m = len(fees)
    if not dist:
        return dict(name=data.get("name"), opened=[], exact_cost=0)
    params = base.settings(m, mode, diagnostic_grid, max(1, max_steps))
    grid = params["grid"]
    threshold_low, _, scale = base.threshold(m + 1)
    weights = [scale * f for f in fees]
    blocks, radii, initial_cost = initial_blocks(y, dist, params)
    initial_copies = sum(block.count for block in blocks)
    assert len(blocks) <= m * (len(dist) + 1)
    eta = Q(1, 1000 * (m + 1))
    error = params["coefficient_error"]
    alpha_low = 1 + 2 / base.exp_bounds(Q(1), min(error, Q(1, 10**9)))[1]
    comparator_f = base.facility_cost(y, fees)
    comparator_c = base.connection_cost(x, dist)
    assert sum(initial_cost) <= comparator_c / (1 - params["trim"])
    target = (1 + eta) * scale * comparator_f + (alpha_low + eta) * comparator_c
    history = []
    for r in range(min(max_steps, params["rounds"]) + 1):
        candidate = complete(blocks, dist, radii, weights, grid)
        weighted_cost = sum(base.integral_cost(candidate, weights, dist))
        certified = weighted_cost <= target
        if (certified and r >= minimum_steps) or r == min(max_steps, params["rounds"]):
            break
        blocks, detail = one_step(blocks, radii, weights, site, dist, params, r, checks)
        history.append(detail)
    final, free, additions = base.augment(candidate, fees, dist, scale, comparator_f, comparator_c)
    actual_cost = sum(base.integral_cost(final, fees, dist))
    finite_factor_lower = threshold_low - Q(1, 200 * (m + 1))
    result = dict(name=data.get("name"), mode=mode, grid=grid, theorem_or_diagnostic_rounds=params["rounds"],
                  initial_physical_copies=initial_copies, initial_block_limit=m * (len(dist) + 1),
                  actual_steps=r, ending_blocks=len(blocks), steps=history,
                  weak_bound_verified_by_rational_inequality=certified,
                  returned_via_verified_early_exit=certified and r < params["rounds"],
                  weighted_base_cost=weighted_cost, weighted_base_target_lower_bound=target,
                  base=sorted(candidate), free_additions=free, greedy_additions=additions,
                  opened=sorted(final), cost=actual_cost, comparator_cost=comparator_f + comparator_c)
    if lp is not None:
        result["exact_lp"] = lp
        result["comparator_is_lp_optimal"] = lp == comparator_f + comparator_c
        result["instance_endpoint_bound_certified"] = actual_cost <= finite_factor_lower * lp
    if r == params["rounds"]:
        result["status"] = "completed full schedule"
    elif certified:
        result["status"] = "certified early exit"
    else:
        result["status"] = "partial trajectory: weak comparator bound not certified"
    return result


def cross_checks():
    stats = Counter()
    for data in base.examples():
        for grid in (2, 3, 4):
            run_case(data, "diagnostic", 2, 2, diagnostic_grid=grid, checks=stats)
    for numerator in (1, 7, 19, 37):
        value = Q(numerator, 43)
        for power in (0, 1, 2, 3, 7, 13, 57, 100, 1001):
            low, high = dyadic_power_interval(value, power, Q(1, 10**12))
            assert low <= value**power <= high
            stats["exact_tail_checks"] += 1
    assert all(stats[key] > 0 for key in
               ("expanded_pivot_rows", "forecast_comparisons", "binary_leaves", "exact_tail_checks"))
    return dict(stats)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--input", type=Path, help="Optional JSON, same schema as end_to_end.py")
    parser.add_argument("--steps", type=int, default=2, help="Limit how many proof-parameter rounds to run")
    parser.add_argument("--minimum-steps", type=int, default=2, help="Run this many rounds before certificate stopping")
    parser.add_argument("--check", action="store_true", help="Also run small-grid cross-checks")
    args = parser.parse_args()
    if min(args.steps, args.minimum_steps) < 0:
        parser.error("Step counts must be nonnegative")
    if args.input:
        cases = [json.loads(args.input.read_text(encoding="utf-8-sig"), parse_float=str)]
    else:
        samples = list(base.examples())
        cases = samples[:2]
    results = [run_case(case, "theorem", args.steps, args.minimum_steps) for case in cases]
    output = {"proof_grid_runs": results}
    if args.check:
        output["small_grid_cross_checks"] = cross_checks()
    print(json.dumps(output, default=str, indent=2))


if __name__ == "__main__":
    main()

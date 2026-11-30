"""Enumerate row laws and full graph fee drifts in an equilateral UFL instance."""
from fractions import Fraction as Q
from itertools import product
import json
import argparse
from pathlib import Path

sites = range(3)
fees = (1, 2, 4)
g, s, phat, radius = Q(1, 2), Q(1, 4), Q(1, 2), Q(4, 3)
p = (1 - 1 / radius) / phat
assert p == Q(1, 2)
off = [(h, i) for i in sites for h in sites if i != h]
current = g*sum(fees)

def experiment(fixed):
    hist = {h: {} for h in sites}
    mean, bad, total = Q(0), Q(0), Q(0)
    records = list(product((0, 1), repeat=(3 if fixed else 6)))
    for bits in records:
        if fixed:
            edges = {(i, i) for i in sites}
            for i, choice in zip(sites, bits):
                sources = [h for h in sites if h != i]
                edges.add((sources[choice], i))
        else:
            edges = {(i, i) for i in sites} | {e for e, b in zip(off, bits) if b}
        wt = Q(1, len(records))
        total += wt
        conditional_change = Q(0)
        for h in sites:
            row = tuple(int((h, i) in edges) for i in sites)
            hist[h][row] = hist[h].get(row, Q(0)) + wt
            after = fees[h] + sum(g * fees[i] for i in sites if not row[i])
            conditional_change += s * g * (after - current)
        mean += wt*conditional_change
        if any(sum((h, i) in edges for h in sites) != 2 for i in sites):
            bad += wt
        if not fixed and len(edges) == 3:
            assert conditional_change == Q(7, 16)
    assert total == 1
    return hist, mean, bad

fixed, m1, b1 = experiment(True)
independent, m2, b2 = experiment(False)
assert fixed == independent and m1 == m2 == 0
assert b1 == 0 and b2 == Q(7, 8)
result = dict(fees=fees, grid=2, live_copies=(1,1,1), distances="equilateral unit",
              taper=str(phat), radius=str(radius), pivot_probability=str(s*g),
              independent_graphs=64, fixed_degree_graphs=8,
              row_laws_identical=True, fee_drifts=[str(m1),str(m2)],
              self_only_graph_probability="1/64", self_only_conditional_fee_drift="7/16",
              independent_graph_probability_of_nonunit_column_count=str(b2))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", type=Path, help="Optional destination for an indented JSON record")
args = parser.parse_args()
if args.output is not None:
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(json.dumps(result))

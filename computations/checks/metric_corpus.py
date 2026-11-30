"""General rational metrics with LP optima certified by choosing dual-compatible opening fees."""
import argparse
import json
import random
import time
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

import compressed_endpoint as algorithm
import end_to_end as reference


def graph_metric(rng, kind):
    m = rng.choice((6, 7, 8, 9))
    n = rng.randrange(6, 15)
    if kind == "two_cycles":
        m = 6
    count = m+n
    edges = [[None]*count for _ in range(count)]
    for i in range(count):
        edges[i][i] = 0

    def edge(i, j, w):
        old = edges[i][j]
        value = w if old is None else min(old, w)
        edges[i][j] = edges[j][i] = value

    length = 1 << rng.choice((4, 7, 13, 24, 48))
    if kind == "two_cycles":
        for start in (0, 3):
            for i in range(3):
                edge(start+i, start+(i+1)%3, 2)
        edge(0, 3, length)
        if rng.randrange(2):
            edge(1, 4, length+3)
        add_bridge = n > 7 and bool(rng.randrange(2))
        for j in range(n - int(add_bridge)):
            g = 3*((j//3) % 2)
            a = j % 3
            edge(m+j, g+a, 1)
            edge(m+j, g+(a+1)%3, 1)
        if add_bridge:
            # A client between the two components creates a genuine cross-cluster decision.
            edge(m+n-1, 0, length//2)
            edge(m+n-1, 3, length//2 + 1)
    elif kind == "graph":
        for i in range(1, count):
            edge(i, rng.randrange(i), rng.choice((1, 2, 5, 11, length, 2*length)))
        for _ in range(count):
            i, j = rng.sample(range(count), 2)
            edge(i, j, rng.choice((1, 3, 12, length//2, 2*length)))
    elif kind == "tree":
        for i in range(1, count):
            edge(i, rng.randrange(i), rng.choice((0, 1, 2, 7, length, 3*length)))
    else:
        positions = [(rng.choice((0, 2, length, length+1, 2*length)), rng.randrange(12))
                     for _ in range(count)]
        for i, (a, b) in enumerate(positions):
            for j, (c, d) in enumerate(positions[:i]):
                edge(i, j, abs(a-c)+abs(b-d))
    for k in range(count):
        for i in range(count):
            if edges[i][k] is None:
                continue
            for j in range(count):
                if edges[k][j] is not None:
                    candidate = edges[i][k]+edges[k][j]
                    if edges[i][j] is None or candidate < edges[i][j]:
                        edges[i][j] = candidate
    scaling = Q(1, rng.choice((1, 7, 19)))
    site = [[scaling*d for d in row[:m]] for row in edges[:m]]
    clients = [[scaling*d for d in row[:m]] for row in edges[m:]]
    return site, clients


def build(seed):
    rng = random.Random(seed)
    kind = ("two_cycles", "graph", "tree", "plane")[seed % 4]
    sites, rows = graph_metric(rng, kind)
    m = len(sites)
    if kind == "two_cycles":
        y = [Q(1, 2)]*m
    else:
        possible = [Q(0), Q(1, 2**40), Q(1, 5), Q(1, 3), Q(1, 2), Q(2, 3), Q(1)]
        y = [rng.choice(possible) for _ in range(m)]
        if sum(y) < 1:
            y[rng.randrange(m)] = 1
        y = list(map(Q, y))
    x = reference.nearest_assignment(y, rows)
    dual = []
    fees = [Q(0)]*m
    for row, assigned in zip(rows, x):
        last_distance = max(d for d, v in zip(row, assigned) if v)
        dearer_sites = [d for d, v, upper in zip(row, assigned, y)
                        if d > last_distance and upper > v]
        if sum(v for d, v in zip(row, y) if d <= last_distance) == 1 and dearer_sites:
            dual_price = last_distance + (min(dearer_sites)-last_distance)*Q(rng.randrange(1, 16), 16)
        else:
            dual_price = last_distance
        dual.append(dual_price)
        for i, distance in enumerate(row):
            fees[i] += max(Q(0), dual_price-distance)
    connection = reference.connection_cost(x, rows)
    lp = reference.facility_cost(y, fees) + connection
    assert lp == sum(dual)
    assert all(sum(max(Q(0), a-row[i]) for a, row in zip(dual, rows)) == fee
               for i, fee in enumerate(fees))
    data = dict(name=f"dual-compatible {kind} {seed}", opening_cost=fees, site_distance=sites,
                client_distance=rows, y=y, x=x)
    return data, kind, lp, connection


def exact_integer(fees, rows):
    # Dynamic programming on masks independently computes every client's nearest open site.
    limit = 1 << len(fees)
    costs = [Q(0)]*limit
    for mask in range(1, limit):
        bit = mask & -mask
        costs[mask] = costs[mask-bit] + fees[bit.bit_length()-1]
    for row in rows:
        nearest = [max(row)]*limit
        for mask in range(1, limit):
            bit = mask & -mask
            nearest[mask] = min(nearest[mask-bit], row[bit.bit_length()-1])
            costs[mask] += nearest[mask]
    return min(costs[1:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=7290000)
    parser.add_argument("--cases", type=int, default=8)
    parser.add_argument("--seconds", type=float, default=0)
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--record", type=Path)
    args=parser.parse_args()
    if args.steps < 2 or args.cases < 1 or args.seconds < 0:
        parser.error("Use at least two steps, a positive case count and a nonnegative time limit")
    stats=Counter()
    examples={}
    roots={}
    start=last=time.monotonic()

    def observe(key, ratio, seed):
        if key not in examples or ratio > examples[key][0]:
            examples[key] = ratio, seed

    def report(status):
        result=dict(status=status, initial_seed=args.seed, final_seed=args.seed+stats["cases"]-1,
                    elapsed_seconds=round(time.monotonic()-start, 3), step_budget=args.steps,
                    counts=dict(stats), extremal_ratios={k:[str(v),seed] for k,(v,seed) in examples.items()})
        if args.record:
            with args.record.open("a",encoding="utf8") as target:
                target.write(json.dumps(result)+"\n")
        if status!="running":
            print(json.dumps(result,indent=2),flush=True)

    while True:
        seed=args.seed+stats["cases"]
        try:
            data,kind,lp,connection=build(seed)
            m=len(data["y"])
            if m not in roots:
                roots[m]=reference.threshold(m+1)[:2]
            lo,hi=roots[m]
            margin=Q(1,200*(m+1))
            out=algorithm.run_case(data,"theorem",args.steps,2)
            integer=exact_integer(data["opening_cost"],data["client_distance"])
            actual=sum(reference.integral_cost(out["opened"],data["opening_cost"],data["client_distance"]))
            assert actual==out["cost"] and lp<=integer<=actual
            good=actual<=(lo-margin)*lp
            weak=out["weak_bound_verified_by_rational_inequality"]
            assert not weak or good
            outside=sum(max(row) for row in data["client_distance"])>3*connection
            stats["cases"]+=1
            stats[kind]+=1
            stats["outside_aggregate_distance_condition"]+=int(outside)
            stats["strict_integrality_gap"]+=int(lp<integer)
            stats["outside_and_strict_gap"]+=int(outside and lp<integer)
            stats["nonuniform_fees"]+=int(len(set(data["opening_cost"]))>1)
            stats["tiny_positive_y"]+=int(min(v for v in data["y"] if v)<Q(1,5000*m*(m+1)))
            stats["weighted_base_certified"]+=int(weak)
            stats["direct_endpoint_certified"]+=int(good)
            stats["budget_exhausted_without_weak_certificate"]+=int(not weak)
            stats["partial_above_endpoint"]+=int(actual>(hi-margin)*lp)
            stats["more_than_two_rounds"]+=int(out["actual_steps"]>2)
            stats["physical_rounds"]+=out["actual_steps"]
            if lp:
                observe("output_over_lp", actual/lp, seed)
                observe("integrality_gap", integer/lp, seed)
            if integer:
                observe("output_over_optimum", actual/integer, seed)
            if connection:
                observe("sum_max_over_connection",sum(map(max,data["client_distance"]))/connection,seed)
        except Exception:
            report(f"failure at seed {seed}")
            raise
        now=time.monotonic()
        if (args.seconds and now-start>=args.seconds) or (not args.seconds and stats["cases"]>=args.cases):
            break
        if now-last>=180:
            report("running")
            last=now
    report("complete")


if __name__=="__main__":
    main()

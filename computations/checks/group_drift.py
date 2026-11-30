"""Certify one-pivot drift on group-compressed finite metrics with rational intervals.

Repeated copies of a group have identical edge marginals. Conditional on a
source, target erasures are independent, so the exact Bernoulli second moment
can be evaluated from multiplicities, even when a group has 2**20 copies.
"""
import argparse
import json
import random
import time
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from checkpoint import save
from oracle_checks import metric
from rational_clock import moment


def taper(ds, sizes, target, delta, p):
    if sum(n for n, d in zip(sizes, ds) if d == 0) >= delta:
        q = [F(0)] * len(ds)
        remaining = delta
        for i in sorted(range(len(ds)), key=lambda i: (i != target, i)):
            if ds[i] == 0:
                selected = min(sizes[i], remaining)
                q[i] = F(selected, sizes[i])
                remaining -= selected
        assert remaining == 0
        return q
    def marginals(r):
        return [max(F(0), min(F(1), (1-r*d)/p)) for d in ds]
    prior_r, prior_total = F(0), sum(sizes)
    for r in sorted({v/d for d in ds if d for v in (1-p, F(1))}):
        q = marginals(r)
        total = sum(n*pr for n, pr in zip(sizes, q))
        if total == delta:
            return q
        if total < delta:
            root = prior_r + (r-prior_r)*(prior_total-delta)/(prior_total-total)
            return marginals(root)
        prior_r, prior_total = r, total
    raise ArithmeticError("taper radius was not bracketed")


def clock_at(x):
    j0 = moment(x, 0, 68)
    j1 = moment(x, 1, 68)
    j2 = moment(x, 2, 68)
    b = (2*j1[0], 2*j1[1])
    k = (3-2*j0[1]-x*b[1], 3-2*j0[0]-x*b[0])
    p = F(round((j1[0]+j1[1])*(1 << 17)), 1 << 18)
    zeta = max(abs(j1[0]-p), abs(j1[1]-p), F(1, 1 << 40))
    assert 0 < p <= F(1,2) and zeta < F(1, 4)
    return k, b, j2, p, zeta


def check(seed, counts, worst):
    rng = random.Random(seed)
    m = rng.randrange(2, 12)
    delta = rng.choice([3, 17, 257, 4093, 2**16, 2**20])
    ds_all, kind = metric(rng, m+2)
    sites = list(range(m))
    if rng.random() < .35:
        sites[-1] = sites[0]
        counts["colocated_cases"] += 1
    client = rng.choice([m, m+1, *sites])
    ds = [ds_all[s][client] for s in sites]
    sizes = [rng.choice((1, delta, rng.randint(1,delta), rng.randint(1,delta))) for _ in sites]
    if sum(sizes) < delta:
        sizes[rng.randrange(m)] = delta
    support = [0]*m
    remaining = delta
    for i in sorted(range(m), key=lambda i: (ds[i], i)):
        support[i] = min(remaining, sizes[i])
        remaining -= support[i]
    assert remaining == 0
    mode = rng.randrange(5)
    if mode == 0:
        alive = [0]*m
    elif mode == 1:
        alive = [min(v, 1) for v in support]
    elif mode == 2:
        alive = support[:]
    else:
        alive = [rng.randrange(v+1) for v in support]
    y = F(sum(alive), delta)
    x = rng.choice([F(0), F(1), F(1,delta), F(3, 5), y, y, y,
                    min(F(1), y+F(1,delta)), max(F(0), y-F(1,delta))])
    k, bcoef, j2, p, zeta = clock_at(x)
    total_mass = sum(F(n,delta) for n in sizes)
    counts["metric_"+kind] += 1
    counts["grid_"+str(delta)] += 1
    counts["x_equals_y"] += x == y
    counts["small_positive_alive"] += 0 < y <= F(1, 100)
    cols = []
    for i in range(m):
        q = taper([ds_all[s][sites[i]] for s in sites], sizes, i, delta, p)
        assert sum(n*pr for n, pr in zip(sizes, q)) == delta
        assert q[i] == 1
        cols.append(q)
    rows = list(zip(*cols))
    V = sum(F(n*d,delta) for n,d in zip(alive,ds))
    radius = max(d for d,n in zip(ds,support) if n)
    backup = min([5*radius]+[d for n,d in zip(sizes,ds) if n == delta])
    alo, ahi = k[0]+y*bcoef[0], k[1]+y*bcoef[1]
    flo, fhi = alo*V+(1-y)*backup, ahi*V+(1-y)*backup
    scale = 2*x*(y-x)*V
    lo, hi = sorted((scale*j2[0], scale*j2[1]))
    for h, q in enumerate(rows):
        inside_mass = F(alive[h],delta)
        outside_mass = F(sizes[h]-alive[h],delta)
        if inside_mass:
            saving_lo = sum(F(n,delta)*(1-pr)*max(0,ds[h]-ahi*d)
                            for n,pr,d in zip(alive,q,ds))
            saving_hi = sum(F(n,delta)*(1-pr)*max(0,ds[h]-alo*d)
                            for n,pr,d in zip(alive,q,ds))
            lo += inside_mass*(ds[h]-fhi-saving_hi)
            hi += inside_mass*(ds[h]-flo-saving_lo)
        if outside_mass:
            ed = sum(F(n,delta)*pr for n,pr in zip(alive,q))
            ev = sum(F(n,delta)*d*pr for n,pr,d in zip(alive,q,ds))
            diagonal = sum(F(n,delta**2)*d*pr*(1-pr) for n,pr,d in zip(alive,q,ds))
            remainder = ed*(V-ev)-diagonal
            assert remainder >= 0
            gain = ed*min(backup,ds[h])
            lo += outside_mass*(gain-ahi*ev-bcoef[1]*remainder)
            hi += outside_mass*(gain-alo*ev-bcoef[0]*remainder)
        counts["source_group_actions"] += bool(inside_mass)+bool(outside_mass)
    rhs_lo = (bcoef[0]/delta+12*zeta)*V
    rhs_hi = (bcoef[1]/delta+12*zeta)*V
    assert lo <= hi
    if lo > rhs_hi:
        raise AssertionError(("rigorous drift violation",seed, str(lo-rhs_hi)))
    if hi > rhs_lo:
        counts["interval_inconclusive"] += 1
    else:
        counts["interval_certified"] += 1
    if V:
        distance = float((rhs_lo-hi)/V)
        if not worst or distance < worst["normalized_certified_slack"]:
            worst.update(seed=seed, normalized_certified_slack=distance,
                         grid=delta, x=str(x), alive_mass=str(y), facility_mass=str(total_mass))
    else:
        counts["zero_alive_cost"] += 1
    counts["cases"] += 1


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=int, default=12312008)
    p.add_argument("--cases", type=int, default=100)
    p.add_argument("--checkpoint", type=Path)
    p.add_argument("--report-every", type=int, default=1000)
    args = p.parse_args()
    c, worst = Counter(), {}
    start = time.monotonic()
    def report(status, **extra):
        data = {"status": status, "start_seed": args.seed, "counts": dict(sorted(c.items())),
                "elapsed_seconds": round(time.monotonic()-start,3), "worst": worst, **extra}
        if args.checkpoint:
            save(args.checkpoint,data)
        print(json.dumps(data),flush=True)
    for i in range(args.cases):
        try:
            check(args.seed+i,c,worst)
        except Exception:
            report("failure",failing_seed=args.seed+i)
            raise
        if (i+1)%args.report_every == 0:
            report("running",last_seed=args.seed+i)
    report("complete",last_seed=args.seed+args.cases-1)

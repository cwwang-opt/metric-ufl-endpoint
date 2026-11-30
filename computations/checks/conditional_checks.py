"""Exact-rational tests of the deterministic conditional-expectation step.

Imports the small metric generator and rational taper construction from
oracle_checks.py. All potential coefficients used for action selection, all
moment formulas, and all comparisons below use fractions.Fraction exactly.
"""
import argparse
import itertools
import json
import random
import time
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from checkpoint import save
from oracle_checks import coefficients, graph_marginals, metric


def exp_potential_coefficients(t, bits):
    x,a,b,_=coefficients(t)
    scale=2**bits
    return F(round((a-x*b)*scale),scale), F(round(b*scale),scale)


def enumerate_outcomes(q):
    random_idx=[i for i,p in enumerate(q) if 0<p<1]
    mandatory={i for i,p in enumerate(q) if p==1}
    for bits in itertools.product((False,True),repeat=len(random_idx)):
        erased=set(mandatory)
        pr=F(1)
        for i,s in zip(random_idx,bits):
            if s:
                erased.add(i)
                pr*=q[i]
            else:
                pr*=1-q[i]
        yield erased,pr


def packed_completion(d,sites,clients,radius,groups,costs,delta):
    """Return a weighted completion from disjoint active facility balls."""
    counts=[groups.count(i) for i in range(len(sites))]
    opened={i for i,n in enumerate(counts) if n==delta}
    closest=lambda j,O: min((d[j][sites[i]] for i in O),default=float("inf"))
    unserved=[j for j in range(len(clients)) if closest(clients[j],opened)>5*radius[j]]
    covered=set()
    chosen=opened.copy()
    for j in sorted(unserved,key=lambda j:(radius[j],j)):
        ball={i for i,n in enumerate(counts) if n and d[clients[j]][sites[i]]<=radius[j]}
        assert not ball.intersection(opened)
        assert sum(counts[i] for i in ball)>=delta
        if covered.isdisjoint(ball):
            chosen.add(min(ball,key=lambda i:(costs[i],i)))
            covered.update(ball)
    assert chosen
    assert sum(costs[i] for i in chosen)<=sum(F(n,delta)*costs[i] for i,n in enumerate(counts))
    for j,R in zip(clients,radius):
        assert closest(j,chosen)<=min(closest(j,opened),5*R)
    return len(chosen-opened)


def case(seed,c,optimise_prefix=False,packing=False):
    rng=random.Random(seed)
    m=rng.randint(2,4)
    delta=rng.choice([2,3])
    unit=F(1,delta)
    ell=F(1,2*m)
    d,kind=metric(rng,m+3)
    sites=list(range(m))
    if rng.random()<.3:
        sites[-1]=sites[0]
    clients=rng.sample(range(m+3),rng.randrange(2,min(5,m+4)))
    costs=[F(rng.randrange(30),rng.randrange(1,5)) for _ in range(m)]
    fscale=F(rng.randrange(1,5),rng.randrange(1,5))
    mult=[rng.randint(0,delta) for i in range(m)]
    if sum(mult)<delta:
        mult[rng.randrange(m)]=delta
    groups=[i for i,n in enumerate(mult) for _ in range(n)]
    ds=[[d[sites[g]][j] for g in groups] for j in clients]
    alive=[set(sorted(range(len(groups)),key=lambda i:row[i])[:delta]) for row in ds]
    radius=[max(row[i] for i in z) for row,z in zip(ds,alive)]
    orig=[True]*len(groups)
    # Include ties by rounding the analytic coefficients at several precisions.
    bits=rng.choice([2,4,8,12,16])
    t=rng.choice([0,.125,.5,2.,6.])
    rounds=rng.randint(1,4)
    for r in range(rounds):
        n=len(groups)
        ds=[[d[sites[g]][j] for g in groups] for j in clients]
        open_g=[g for g in range(m) if groups.count(g)==delta]
        cap=[min([5*R]+[d[sites[g]][j] for g in open_g]) for j,R in zip(clients,radius)]
        k,b=exp_potential_coefficients(t,bits)
        k2,b2=exp_potential_coefficients(t+float(ell),bits)
        discount=(1-ell)**(rounds-r-1)
        qrows,_=graph_marginals(d,groups,sites,delta,coefficients(t)[2]/2)
        actions=[None,*range(n)]
        def client_value(j,keep,backup,q):
            ey=sum(1-q[i] for i in keep)*unit
            ev=sum(ds[j][i]*(1-q[i]) for i in keep)*unit
            eyv=ey*ev+sum(ds[j][i]*q[i]*(1-q[i]) for i in keep)*unit**2
            return k2*ev+b2*eyv+(1-ey)*backup+discount*5*radius[j]*ey
        # Alive labels are fixed before an action. Distinguish analysis discards
        # from physical removal so a kept original copy can still pay for opening.
        def spec(h):
            retained=[]
            rhs=[]
            for j,z in enumerate(alive):
                aj=k+b*len(z)*unit
                backup=cap[j] if h is None else min(cap[j],ds[j][h])
                if h is not None and h in z:
                    keep={i for i in z if aj*ds[j][i]<ds[j][h]}
                    c["strict_comparison_ties"]+=sum(aj*ds[j][i]==ds[j][h] for i in z)
                    if optimise_prefix:
                        ordered=sorted(z,key=lambda i:(ds[j][i],i))
                        choices=[set(ordered[:i]) for i in range(len(ordered)+1)]
                        assert keep in choices
                        scores=[client_value(j,prefix,backup,qrows[h]) for prefix in choices]
                        best=min(range(len(scores)),key=scores.__getitem__)
                        original=scores[choices.index(keep)]
                        assert scores[best]<=original
                        c["prefix_candidates"]+=len(scores)
                        c["strict_prefix_improvements"]+=scores[best]<original
                        keep=choices[best]
                else:
                    keep=z
                retained.append(keep)
                rhs.append(backup)
            return retained,rhs
        specs=[spec(h) for h in actions]
        wo=sum(costs[g] for g in groups)*unit
        wold=sum(costs[g] for i,g in enumerate(groups) if orig[i])*unit

        def analytic(a,q):
            h=actions[a]
            retained,rhs=specs[a]
            next_w=wo-sum(q[i]*costs[g] for i,g in enumerate(groups))*unit
            if h is not None:
                next_w+=costs[groups[h]]
            next_orig=wold-sum(q[i]*costs[g] for i,g in enumerate(groups) if orig[i])*unit
            val=fscale*next_w
            if not packing:
                val+=fscale*discount*(delta-1)*next_orig
            for j,keep in enumerate(retained):
                val+=client_value(j,keep,rhs[j],q)
            return val

        def realized(a,erased):
            h=actions[a]
            keepidx=[i for i in range(n) if i not in erased]
            nxt=[groups[i] for i in keepidx]+([] if h is None else [groups[h]]*delta)
            nold=[orig[i] for i in keepidx]+([] if h is None else [False]*delta)
            nv=fscale*unit*sum(costs[g] for g in nxt)
            if packing:
                added=packed_completion(d,sites,clients,radius,nxt,costs,delta)
                c["checked_packing_completions"]+=1
                c["packing_added_sites"]+=added
            else:
                nv+=fscale*unit*discount*(delta-1)*sum(
                    costs[g] for g,v in zip(nxt,nold) if v)
            newalive=[]
            for j,keep in enumerate(specs[a][0]):
                kept=[i for i in keepidx if i in keep]
                y=len(kept)*unit
                v=sum(ds[j][i] for i in kept)*unit
                newcap=min([5*radius[j]]+[d[sites[g]][clients[j]] for g in range(m) if nxt.count(g)==delta])
                assert newcap==specs[a][1][j]
                nv+=(k2+b2*y)*v+(1-y)*newcap+discount*5*radius[j]*y
                newalive.append({ii for ii,i in enumerate(keepidx) if i in keep})
            return nv,nxt,nold,newalive

        vals=[]
        laws=[[F(0)]*n]+qrows
        for a,q in enumerate(laws):
            brute=F(0)
            for erased,pr in enumerate_outcomes(q):
                brute+=pr*realized(a,erased)[0]
                c["outcomes"]+=1
            val=analytic(a,q)
            assert val==brute,(seed,r,a,val,brute)
            vals.append(val)
        mean=(1-ell*unit*n)*vals[0]+ell*unit*sum(vals[1:])
        chosen=min(range(len(vals)),key=vals.__getitem__)
        reduced=vals[chosen]
        assert reduced<=mean
        q=list(laws[chosen])
        for i,p in enumerate(q):
            if 0<p<1:
                q[i]=F(0)
                low=analytic(chosen,q)
                q[i]=F(1)
                high=analytic(chosen,q)
                assert reduced==(1-p)*low+p*high
                reduced=min(low,high)
                q[i]=F(int(high<low))
                c["conditionally_fixed_bits"]+=1
        result=realized(chosen,{i for i,p in enumerate(q) if p==1})
        assert result[0]==reduced<=mean
        if chosen==0:
            c["idle_selected"]+=1
        else:
            c["pivot_selected"]+=1
        c["states"]+=1
        c["source_or_idle_choices"]+=len(laws)
        groups,orig,alive=result[1:]
        t+=float(ell)
    c["cases"]+=1
    c["metric_"+kind]+=1


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=6135000)
    p.add_argument("--cases",type=int,default=100)
    p.add_argument("--checkpoint",type=Path)
    p.add_argument("--optimise-prefix",action="store_true",help="minimize over distance prefixes for each eligible client")
    p.add_argument("--packing",action="store_true",help="charge weighted completion using disjoint active facility balls")
    a=p.parse_args()
    c=Counter()
    start=time.monotonic()
    def report(status):
        data={"status":status,"start_seed":a.seed,"optimise_prefix":a.optimise_prefix,"packing":a.packing,"elapsed_seconds":round(time.monotonic()-start,3),"counts":dict(sorted(c.items()))}
        if a.checkpoint:
            save(a.checkpoint,data)
        print(json.dumps(data),flush=True)
    for i in range(a.cases):
        try:
            case(a.seed+i,c,a.optimise_prefix,a.packing)
        except Exception:
            report("failure at "+str(a.seed+i))
            raise
        if i%1000==999:
            report("running")
    report("complete")

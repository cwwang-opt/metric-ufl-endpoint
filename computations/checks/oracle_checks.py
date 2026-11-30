"""Enumerate one-pivot rounding transitions on small finite metrics.

The taper and its edge marginals are rational. Transcendental potentials and
outcome sums are evaluated in double precision. This tests the proof formulas,
including the independent-target two-moment calculation, not the theorem itself.
"""
import argparse
import itertools
import json
import math
import random
import time
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from checkpoint import save


def coefficients(clock):
    x = math.exp(-clock)
    # These series avoid cancellation near x = 0.
    moments = [0.0] * 3
    v = 1.0
    for k in range(26):
        for p in range(3):
            moments[p] += v / (k+p+1)
        v *= -x / (k+1)
    a0, b, db = 3-2*moments[0], 2*moments[1], -2*moments[2]
    return x, a0, b, db


def metric(rng, n):
    mode=rng.choice(("line","l1","star","graph","uniform"))
    points = [(rng.randrange(7),rng.randrange(7)) for _ in range(n)]
    weights=[rng.randrange(1,10) for _ in range(n)]
    d=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            if mode=="line":
                v=abs(points[i][0]-points[j][0])
            elif mode=="l1":
                v=sum(abs(x-y) for x,y in zip(points[i],points[j]))
            elif mode=="star":
                v=weights[i]+weights[j]
            elif mode=="uniform":
                v=1
            else:
                v=rng.randrange(1,20)
            d[i][j]=d[j][i]=v
    if mode=="graph":
        for k in range(n):
            for i in range(n):
                for j in range(i):
                    d[i][j]=d[j][i]=min(d[i][j],d[i][k]+d[j][k])
    return d,mode


def target_column(distances, groups, target, delta, p_hat):
    z=[i for i,d in enumerate(distances) if d==0]
    if len(z)>=delta:
        z.sort(key=lambda k: (groups[k]!=groups[target],k))
        selected=set(z[:delta])
        return [F(int(k in selected)) for k in range(len(groups))]
    breaks=sorted({F(0)}|{x/d for d in distances if d>0 for x in (1-p_hat,F(1))})
    def probs(r):
        return [max(F(0),min(F(1),(1-r*d)/p_hat)) for d in distances]
    # Find the inverse radius of the piece where the sum crosses delta.
    last_r,last_sum=breaks[0],F(len(groups))
    for r in breaks[1:]:
        qs=probs(r)
        sm=sum(qs)
        if sm==delta:
            return qs
        if sm<delta:
            r=last_r+(last_sum-delta)*(r-last_r)/(last_sum-sm)
            return probs(r)
        last_r,last_sum=r,sm
    raise AssertionError("missing taper radius")


def graph_marginals(d, groups, sites, delta, p):
    p_hat=F(round(p*65536),65536)
    col=[]
    # The zero-radius rule may depend on the target's labeled group.
    cached={}
    for i,group in enumerate(groups):
        if group not in cached:
            ds=[d[sites[g]][sites[group]] for g in groups]
            qs=target_column(ds,groups,i,delta,p_hat)
            assert sum(qs)==delta
            assert all(q==1 for q,g in zip(qs,groups) if g==group)
            cached[group]=qs
        col.append(cached[group])
    return list(zip(*col)),abs(float(p_hat)-p)


def subsets(qs):
    forced={i for i,p in enumerate(qs) if p==1}
    uncertain=[(i,float(p)) for i,p in enumerate(qs) if 0<p<1]
    for bits in itertools.product((False,True),repeat=len(uncertain)):
        erased=set(forced)
        prob=1.0
        for (i,p),erase in zip(uncertain,bits):
            if erase:
                erased.add(i)
                prob*=p
            else:
                prob*=1-p
        yield erased,prob


def stats(yset, distances, delta):
    return len(yset)/delta, sum(distances[i] for i in yset)/delta


def value(clock_params, y, v, backup):
    x,a,b,_=clock_params
    return (a+b*(y-x))*v + (1-y)*backup


def summation_formula(alive,ds,qs,delta,keep):
    # Exact expectation formulas for sum(Y_i), sum(d_i Y_i), and their product.
    probabilities=[(i,1-float(qs[i])) for i in alive if keep(i)]
    ey=sum(p for i,p in probabilities)/delta
    ev=sum(ds[i]*p for i,p in probabilities)/delta
    eyv=ey*ev+sum(ds[i]*p*(1-p) for i,p in probabilities)/(delta*delta)
    return ey,ev,eyv


def assert_close(a,b,scale,tag):
    err=abs(a-b)/max(1,scale)
    if err>5e-11:
        raise AssertionError((tag,a,b,scale,err))
    return err


def assert_le(a,b,scale,tag):
    violation=(a-b)/max(1,scale)
    if violation>5e-10:
        raise AssertionError((tag,a,b,scale,violation))
    return violation


def one_case(seed, counts, maxima):
    rng=random.Random(seed)
    m=rng.randrange(2,6)
    delta=rng.choice((2,3,4))
    if m*delta>16:
        delta=3
    raw_d,mode=metric(rng,m+2)
    sites=list(range(m))
    if rng.random()<.35:
        sites[-1]=sites[0]
        counts["colocated_group_cases"]+=1
    client=rng.choice((m,m+1,*sites))
    mult=[rng.randint(0,delta) for _ in range(m)]
    if sum(mult)<delta:
        mult[rng.randrange(m)]=delta
    costs=[rng.choice((0,1,2,17,113)) for _ in range(m)]
    groups=[g for g,n in enumerate(mult) for _ in range(n)]
    initial_ds=[raw_d[sites[g]][client] for g in groups]
    initial=sorted(range(len(groups)),key=lambda i:(initial_ds[i],i))[:delta]
    alive=set(initial)
    R=max(initial_ds[i] for i in initial)
    V0=sum(initial_ds[i] for i in initial)/delta
    counts["initial_zero_connection"]+=V0==0
    counts["metric_"+mode]+=1
    clock=rng.choice((0.0,.0625,.5,1.0,4.0,12.0))
    step=min(.8/m, rng.choice((.0005,.005,.02,.1)))
    # Track which current copies descend unchanged from the starting state.
    orig=[True]*len(groups)
    history_steps=rng.randrange(1,5)
    for s in range(history_steps):
        n=len(groups)
        oldmult=[groups.count(i) for i in range(m)]
        ds=[raw_d[sites[g]][client] for g in groups]
        opened=[g for g,n_g in enumerate(oldmult) if n_g==delta]
        b=min([5*R]+[raw_d[sites[g]][client] for g in opened])
        now=coefficients(clock)
        nxt=coefficients(clock+step)
        x,a0,B,db=now
        xn,an,Bn,_=nxt
        y,V=stats(alive,ds,delta)
        a=a0+B*(y-x)
        f=value(now,y,V,b)
        dot=-x*(y-x)*db*V
        qrows,zeta=graph_marginals(raw_d,groups,sites,delta,B/2)
        w0=sum(costs[g] for g in groups)/delta
        # Idle has source probability 1 minus n times step/delta.
        idle=1-n*step/delta
        assert idle>=0
        efixed=idle*f
        enext=idle*value(nxt,y,V,b)
        em=[idle*v/delta for v in oldmult]
        old_orig=[sum(orig[i] for i in range(n) if groups[i]==g)/delta for g in range(m)]
        eorig=[idle*v for v in old_orig]
        alive_mean=idle*y
        gen=0.
        counts["empty_alive_states"]+=not alive
        counts["partial_alive_states"]+=0<len(alive)<delta
        counts["integral_group_states"]+=bool(opened)
        counts["idle_actions"]+=1
        for h,qs in enumerate(qrows):
            bnew=min(b,ds[h])
            in_set=h in alive
            keep=lambda i: not in_set or a*ds[i]<ds[h]
            e_y,e_v,e_yv=summation_formula(alive,ds,qs,delta,keep)
            analytic_nxt=(an-Bn*xn)*e_v+Bn*e_yv+(1-e_y)*bnew
            if in_set:
                source_bound=ds[h]-sum((1-float(qs[i]))*max(0.,ds[h]-a*ds[i]) for i in alive)/delta-f
            else:
                ed=sum(float(qs[i]) for i in alive)/delta
                evrem=sum(ds[i]*float(qs[i]) for i in alive)/delta
                cross=ed*evrem+sum(ds[i]*float(qs[i])*(1-float(qs[i])) for i in alive)/delta**2
                source_bound=ed*bnew-a*evrem-B*(ed*V-cross)
            gen+=source_bound/delta
            true_fixed=true_nxt=true_y=prob_total=0.
            unit=step/delta
            for erased,pr in subsets(qs):
                newalive={i for i in alive if i not in erased and keep(i)}
                yy,vv=stats(newalive,ds,delta)
                vf=value(now,yy,vv,bnew)
                vn=value(nxt,yy,vv,bnew)
                true_fixed+=pr*vf
                true_nxt+=pr*vn
                true_y+=pr*yy
                prob_total+=pr
                newmult=[z for z in oldmult]
                origmult=[u*delta for u in old_orig]
                for i in erased:
                    newmult[groups[i]]-=1
                    origmult[groups[i]]-=orig[i]
                assert newmult[groups[h]]==0
                newmult[groups[h]]=delta
                assert all(newmult[g]==delta for g in opened)
                for g in range(m):
                    em[g]+=unit*pr*newmult[g]/delta
                    eorig[g]+=unit*pr*origmult[g]/delta
                conn=min(raw_d[sites[g]][client] for g,n_g in enumerate(newmult) if n_g)
                assert_le(conn,vn+5*R*yy,max(R,V0),"terminal connection")
                endcost=sum(costs[g] for g,n_g in enumerate(newmult) if n_g)
                frac=sum(c*n_g/delta for c,n_g in zip(costs,newmult))
                bonus=(delta-1)*sum(c*v/delta for c,v in zip(costs,origmult))
                assert_le(endcost,frac+bonus,endcost,"terminal opening")
                counts["enumerated_outcomes"]+=1
            assert_close(prob_total,1,1,"law")
            err=assert_close(true_nxt,analytic_nxt,R,"next two moments")
            maxima["two_moment_normalized_error"]=max(maxima.get("two_moment_normalized_error",0),err)
            assert_le(true_fixed-f,source_bound,R,"individual source bound")
            efixed+=unit*true_fixed
            enext+=unit*true_nxt
            alive_mean+=unit*true_y
            counts["source_actions"]+=1
            counts["source_discards_cheaper_test"]+=in_set and any(not keep(i) and float(qs[i])<1 for i in alive)
            counts["stochastic_source_actions"]+=any(0<p<1 for p in qs)
        # Hold the facility-by-facility claim and identity decay to strict equality.
        for g in range(m):
            assert_close(em[g],oldmult[g]/delta,1,"facility marginal")
            assert_close(eorig[g],(1-step)*old_orig[g],1,"old identity survival")
        assert_close(sum(w*v for w,v in zip(costs,em)),w0,w0,"weighted opening")
        assert_le(alive_mean,(1-step)*y,1,"analysis survival")
        assert_le(efixed-f,step*gen,R,"physical frozen-time transition")
        violation=assert_le(dot+gen,(B/delta+12*zeta)*V,V0,"ideal graph drift")
        maxima["max_normalized_drift_residual"]=max(maxima.get("max_normalized_drift_residual",-math.inf),violation)
        assert_le(enext-f,
                  step*((1/delta+12*zeta)*V+(2*delta+4)*step*V0),
                  V0,"full time step")
        counts["states"]+=1
        # Advance through a possible trajectory. Bias toward an actual pivot to
        # exercise resets; the enumerated distribution above always includes idle.
        if s+1<history_steps and rng.random()<.90:
            h=rng.randrange(n)
            erased={i for i,p in enumerate(qrows[h]) if rng.random()<float(p)}
            outidx=[i for i in range(n) if i not in erased]
            alive={j for j,i in enumerate(outidx) if i in alive and (h not in alive or a*ds[i]<ds[h])}
            groups=[groups[i] for i in outidx]+[groups[h]]*delta
            orig=[orig[i] for i in outidx]+[False]*delta
            counts["trajectory_updates"]+=1
        clock+=step
    counts["cases"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=20261128)
    p.add_argument("--cases",type=int,default=100)
    p.add_argument("--seconds",type=float,default=0)
    p.add_argument("--progress-sec",type=float,default=60)
    p.add_argument("--checkpoint",type=Path)
    p.add_argument("--stop-file",type=Path)
    args=p.parse_args()
    count=Counter()
    maxima={}
    start=time.monotonic()
    next_log=args.progress_sec
    def report(state,**extra):
        result={"status":state,"start_seed":args.seed,"elapsed_seconds":round(time.monotonic()-start,3),
                "counts":dict(sorted(count.items())),"numerics":maxima,**extra}
        if args.checkpoint:
            save(args.checkpoint,result)
        print(json.dumps(result),flush=True)
    i=0
    try:
        while (args.seconds>0 and time.monotonic()-start<args.seconds) or (args.seconds<=0 and i<args.cases):
            if args.stop_file and args.stop_file.exists():
                report("stopped")
                return
            one_case(args.seed+i,count,maxima)
            i+=1
            if time.monotonic()-start>=next_log:
                report("running",last_seed=args.seed+i-1)
                next_log=time.monotonic()-start+args.progress_sec
    except Exception as exc:
        report("failure",failing_seed=args.seed+i,error=repr(exc))
        raise
    report("complete",last_seed=args.seed+i-1)


if __name__=="__main__":
    main()

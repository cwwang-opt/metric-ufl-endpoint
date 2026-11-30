"""Exact-rational miniature implementation of the UFL endpoint construction.

Run python end_to_end.py for diagnostic-parameter built-in examples.
Run python end_to_end.py --mode theorem-parameters to print the proof settings
without allocating any copies. The --mode theorem option actually runs them.

A JSON input has opening_cost, site_distance (m by m), client_distance
(n by m), optional y (m entries), optional x (n by m), and optional name.
Rational strings such as "7/9" and finite decimals are supported. For m<=4
the program computes the exact natural LP itself. Larger inputs must supply
y; if x is omitted, the least expensive fractional assignment is used.
The diagnostic grid and time horizon are intentionally coarse. Neither mode
uses floating point to choose a pivot, an edge bit, or an open facility.
"""
import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path


def ceiling(value):
    return -(-value.numerator // value.denominator)


def dyadic(value, error):
    denominator=1
    while Q(1,denominator)>error:
        denominator*=2
    return Q((value*denominator).__floor__(),denominator)


def exp_bounds(value, error):
    """Taylor lower bound and geometric upper tail bound for exp(value)."""
    assert value>=0
    value=Q(value)
    partial=term=Q(1)
    degree=0
    while True:
        if degree+2>value:
            remainder=(term*value/(degree+1))/(1-value/(degree+2))
            if remainder<=error:
                return partial,partial+remainder
        degree+=1
        term*=value/degree
        partial+=term


def threshold(K):
    error=Q(1,100000*K)
    low,high=Q(46,100),Q(47,100)
    assert low*exp_bounds(1+low,error)[1]<2<high*exp_bounds(1+high,error)[0]
    while high-low>error:
        mid=(low+high)/2
        left,right=exp_bounds(1+mid,error/4)
        if mid*left>2:
            high=mid
        elif mid*right<2:
            low=mid
        else:
            # The derivative of v exp(1+v)-2 exceeds one on this interval.
            low,high=max(low,mid-error/3),min(high,mid+error/3)
    lower_margin=exp_bounds(high+Q(3,100*K),error)[1]
    upper_margin=exp_bounds(low+Q(4,100*K),error)[0]
    scale=dyadic((lower_margin+upper_margin)/2,error)
    assert lower_margin<=scale<=upper_margin
    return 1+low,1+high,scale


def clock_coefficients(time, eps):
    """Return dyadic K=A-xB, B, P with absolute error <=eps."""
    inner=eps/32
    l,r=exp_bounds(time,inner)
    x=dyadic((1/l+1/r)/2,inner)
    x=min(Q(1),max(Q(0),x))
    assert max(abs(x-1/r),abs(x-1/l))<=2*inner
    # Integrated exponential power series, for x in [0,1]. Each next
    # term bounds the entire alternating remainder in its respective sum.
    degree=0
    term=Q(1)
    integral0=Q(1)
    integral1=Q(1,2)
    while True:
        degree+=1
        term*=-x/degree
        if abs(term)<=inner:
            remainder0=abs(term)/(degree+1)
            remainder1=abs(term)/(degree+2)
            break
        integral0+=term/(degree+1)
        integral1+=term/(degree+2)
    b=dyadic(2*integral1,inner)
    k=dyadic(3-2*integral0-2*x*integral1,inner)
    # Both exact derivatives in x have modulus at most 2/3.
    assert 2*remainder0+2*remainder1+inner+Q(4,3)*inner<=eps
    taper=min(Q(1,2),b/2)
    assert 0<taper<=Q(1,2)
    return k,b,taper


def settings(m,mode,grid,rounds):
    eta=Q(1,1000*(m+1))
    if mode=="diagnostic":
        return dict(grid=grid,rounds=rounds,step=Q(1,m+1),trim=Q(1,100),
                    taper_error=Q(1,1000),coefficient_error=Q(1,10000*(rounds+1)))
    u=eta/5
    delta=1
    while True:
        horizon=0
        while 2**horizon<100*delta/u:
            horizon+=1
        if m<=u*u*delta and horizon+1<=u*delta/100:
            break
        delta*=2
    step=u/(100*(m+2)*(horizon+1))
    t=ceiling(horizon/step)
    return dict(grid=delta,rounds=t,step=step,trim=u,
                taper_error=u/(1200*(horizon+1)),coefficient_error=u/(100*(t+1)))


def nearest_assignment(y, distances):
    assignment=[]
    for row in distances:
        chosen=[Q(0)]*len(y)
        left=Q(1)
        for i in sorted(range(len(y)),key=row.__getitem__):
            chosen[i]=min(left,y[i])
            left-=chosen[i]
        assert left==0
        assignment.append(chosen)
    return assignment


def facility_cost(y,fees):
    return sum(v*f for v,f in zip(y,fees))


def connection_cost(x,distances):
    return sum(sum(v*d for v,d in zip(assign,row)) for assign,row in zip(x,distances))


def integral_cost(opened,fees,distances):
    return sum(fees[i] for i in opened),sum(min(row[i] for i in opened) for row in distances)


def intersection(system,m):
    rows=[[Q(value) for value in coefficients]+[Q(rhs)] for coefficients,rhs in system]
    for j in range(m):
        pivot=next((i for i in range(j,m) if rows[i][j]),None)
        if pivot is None:
            return None
        rows[j],rows[pivot]=rows[pivot],rows[j]
        pivot_value=rows[j][j]
        rows[j]=[v/pivot_value for v in rows[j]]
        for i in range(m):
            if i!=j and rows[i][j]:
                factor=rows[i][j]
                rows[i]=[a-factor*b for a,b in zip(rows[i],rows[j])]
    return tuple(row[-1] for row in rows)


def exact_small_lp(fees,distances):
    """All vertices of the piecewise-linear nearest-unit assignment cost."""
    m=len(fees)
    equations=set()
    for i in range(m):
        singleton=tuple(int(group==i) for group in range(m))
        equations.update(((singleton,0),(singleton,1)))
    for row in distances:
        prefix=[0]*m
        for i in sorted(range(m),key=row.__getitem__):
            prefix[i]=1
            equations.add((tuple(prefix),1))
    candidates=set()
    for basis in combinations(sorted(equations),m):
        y=intersection(basis,m)
        if y is not None and min(y)>=0 and max(y)<=1 and sum(y)>=1:
            candidates.add(y)
    def value(y):
        return facility_cost(y,fees)+connection_cost(nearest_assignment(y,distances),distances)
    best=min(candidates,key=lambda y:(value(y),y))
    return value(best),best


def from_json(data):
    fees=list(map(Q,data["opening_cost"]))
    site=[list(map(Q,row)) for row in data["site_distance"]]
    dist=[list(map(Q,row)) for row in data["client_distance"]]
    m=len(fees)
    if not m or min(fees)<0 or len(site)!=m or any(len(row)!=m for row in site+dist):
        raise ValueError("Invalid dimensions or negative opening costs")
    if any(min(row)<0 for row in site+dist):
        raise ValueError("Negative distance")
    for i in range(m):
        for h in range(m):
            if site[i][i] or site[i][h]!=site[h][i]:
                raise ValueError("Site distances must form a pseudometric")
            if any(site[i][h]>site[i][t]+site[t][h] for t in range(m)):
                raise ValueError("Site triangle inequality failed")
            if any(not abs(row[i]-row[h])<=site[i][h]<=row[i]+row[h] for row in dist):
                raise ValueError("A triangle containing a client failed")
    if not dist:
        return fees,site,dist,[],[],Q(0)
    lp,auto_y=exact_small_lp(fees,dist) if m<=4 else (None,None)
    if "y" not in data and auto_y is None:
        raise ValueError("Supply feasible y for inputs larger than four facilities")
    y=list(map(Q,data["y"])) if "y" in data else auto_y
    if len(y)!=m or min(y)<0 or max(y)>1 or sum(y)<1:
        raise ValueError("Infeasible y")
    x=[list(map(Q,row)) for row in data["x"]] if "x" in data else nearest_assignment(y,dist)
    if len(x)!=len(dist) or any(len(row)!=m or sum(row)!=1
         or any(not 0<=v<=y[i] for i,v in enumerate(row)) for row in x):
        raise ValueError("Infeasible x")
    return fees,site,dist,y,x,lp


def taper_columns(active, site, grid, taper):
    """For each target, solve for the largest feasible reciprocal radius."""
    groups=[group for _,group in active]
    columns=[]
    for target,group in enumerate(groups):
        dist=[site[group][source_group] for source_group in groups]
        colocated=sorted((j for j,d in enumerate(dist) if not d),
                         key=lambda j:(groups[j]!=group,j))
        if len(colocated)>=grid:
            keep=set(colocated[:grid])
            col=[Q(int(j in keep)) for j in range(len(active))]
        else:
            positive=set(d for d in dist if d>0)
            knots=sorted({Q(0)} | {(1-taper)/d for d in positive} | {1/d for d in positive})
            def marginals(q):
                return [min(Q(1),max(Q(0),(1-d*q)/taper)) for d in dist]
            for left,right in reversed(list(zip(knots,knots[1:]))):
                upper,lower=sum(marginals(left)),sum(marginals(right))
                if upper>=grid>=lower and upper>lower:
                    inverse=left+(right-left)*(upper-grid)/(upper-lower)
                    col=marginals(inverse)
                    assert inverse>0
                    break
            else:
                raise AssertionError("No feasible minimum taper radius")
        assert sum(col)==grid and all(col[h]==1 for h in range(len(groups)) if groups[h]==group)
        columns.append(col)
    return columns


def group_integrals(active,grid):
    return {group for group,size in Counter(group for _,group in active).items() if size==grid}


def backup_caps(active,grid,dist,radii):
    integral=group_integrals(active,grid)
    return [min([5*r]+[row[i] for i in integral]) for r,row in zip(radii,dist)]


def survivors_for_pivot(active,alive,dist,order,k,b,grid,pivot):
    eligible=[]
    uid,group=active[pivot]
    for j,original_ids in enumerate(alive):
        a=k+b*Q(len(original_ids),grid)
        eligible.append([i for i in order[j] if active[i][0] in original_ids
                         and (uid not in original_ids or a*dist[j][active[i][1]]<dist[j][group])])
    return eligible


def forecast(probs,eligible,active,weights,dist,caps,radii,grid,k,b,tail,reset):
    """Exact expected proxy given a pivot and any already fixed target bits."""
    g=Q(1,grid)
    value=sum(g*p*weights[group] for p,(_,group) in zip(probs,active))
    if reset is not None:
        value+=weights[reset]
    for j,possible in enumerate(eligible):
        ey=ev=cov=Q(0)
        for i in possible:
            d=dist[j][active[i][1]]
            p=probs[i]
            ey+=g*p
            ev+=g*p*d
            cov+=g*g*d*p*(1-p)
        value+=(k+b*ey)*ev+b*cov+(1-ey)*caps[j]+5*radii[j]*tail*ey
    return value


def completion(active,initial_units,grid,dist,radii,weights):
    present={i for i,_ in active}
    integral=group_integrals(active,grid)
    sizes=Counter(group for _,group in active)
    occupied=set()
    opened=set(integral)
    for j in sorted(range(len(dist)),key=radii.__getitem__):
        cap=5*radii[j]
        served=any(dist[j][group]<=cap for group in integral)
        assert initial_units[j]<=present or served
        if served:
            continue
        ball={i for i in sizes if dist[j][i]<=radii[j]}
        assert sum(sizes[i] for i in ball)>=grid and ball.isdisjoint(integral)
        if ball.isdisjoint(occupied):
            opened.add(min(ball,key=lambda i:(weights[i],i)))
            occupied.update(ball)
    assert all(min(row[i] for i in opened)<=cap for row,cap in zip(dist,backup_caps(active,grid,dist,radii)))
    assert sum(weights[i] for i in opened)<=Q(sum(weights[i] for _,i in active),grid)
    return opened


def deterministic_round(y,x,weights,site,dist,params):
    grid=params["grid"]
    rounds=params["rounds"]
    step=params["step"]
    trim=params["trim"]
    kappa=params["coefficient_error"]
    zeta=params["taper_error"]
    m=len(y)
    copies=[0 if yi<trim/m else ceiling(grid*min(Q(1),yi/(1-trim))) for yi in y]
    active=list(enumerate(i for i,num in enumerate(copies) for _ in range(num)))
    next_id=len(active)
    units=[set(sorted(range(len(active)),key=lambda i:row[active[i][1]])[:grid]) for row in dist]
    alive=[set(unit) for unit in units]
    radii=[max(row[active[i][1]] for i in unit) for row,unit in zip(dist,units)]
    j0=sum(Q(sum(row[active[i][1]] for i in unit),grid) for row,unit in zip(dist,units))
    assert j0<=connection_cost(x,dist)/(1-trim)
    for j,row in enumerate(x):
        retained=sum(v for i,v in enumerate(row) if copies[i])
        assert retained>=1-trim and all(v/retained<=Q(copies[i],grid)
                                        for i,v in enumerate(row) if copies[i])
    coeff=clock_coefficients(Q(0),min(zeta,kappa))
    stats=Counter()
    trace=[]
    local_slack=Q(0)
    for r in range(rounds):
        k,b,taper=coeff
        coeff=clock_coefficients((r+1)*step,min(zeta,kappa))
        next_k,next_b,_=coeff
        previous_integral=group_integrals(active,grid)
        caps=backup_caps(active,grid,dist,radii)
        groups=[group for _,group in active]
        order=[sorted(range(len(active)),key=lambda i:row[groups[i]]) for row in dist]
        unchanged=[[i for i in order[j] if active[i][0] in alive[j]] for j in range(len(dist))]
        tail=(1-step)**(rounds-r-1)
        certain=[Q(1)]*len(active)
        previous=forecast(certain,unchanged,active,weights,dist,caps,radii,grid,k,b,(1-step)*tail,None)
        idle_prob=1-step*Q(len(active),grid)
        idle_value=forecast(certain,unchanged,active,weights,dist,caps,radii,grid,next_k,next_b,tail,None)
        candidates=[(idle_value,-1,certain,unchanged,caps)] if idle_prob else []
        expected=idle_prob*idle_value
        columns=taper_columns(active,site,grid,taper)
        for h,group in enumerate(groups):
            probs=[1-col[h] for col in columns]
            eligible=survivors_for_pivot(active,alive,dist,order,k,b,grid,h)
            new_caps=[min(cap,row[group]) for cap,row in zip(caps,dist)]
            val=forecast(probs,eligible,active,weights,dist,new_caps,radii,grid,next_k,next_b,tail,group)
            expected+=step*val/grid
            candidates.append((val,h,probs,eligible,new_caps))
        upper_error=(step*(Q(1,grid)+12*zeta+2*kappa+(1+Q(4*m,3))*step)+4*kappa)*j0
        assert expected<=previous+upper_error
        local_slack+=upper_error
        best,h,probs,eligible,new_caps=min(candidates,key=lambda candidate:(candidate[0],candidate[1]))
        assert best<=expected
        if h<0:
            stats["idle_steps"]+=1
            trace.append(None)
        else:
            group=groups[h]
            old=best
            for i,p in enumerate(probs):
                if p in (0,1):
                    continue
                values=[]
                for bit in (0,1):
                    probs[i]=Q(bit)
                    values.append(forecast(probs,eligible,active,weights,dist,new_caps,radii,
                                           grid,next_k,next_b,tail,group))
                assert (1-p)*values[0]+p*values[1]==old
                bit=int(values[1]<values[0])
                probs[i]=Q(bit)
                old=values[bit]
                stats["conditional_bits"]+=1
            assert old<=best
            alive=[{active[i][0] for i in options if probs[i]} for options in eligible]
            active=[item for i,item in enumerate(active) if probs[i]]
            assert all(g!=group for _,g in active)
            active.extend((next_id+index,group) for index in range(grid))
            next_id+=grid
            assert previous_integral<=group_integrals(active,grid)
            trace.append(group)
            stats["pivot_steps"]+=1
        if r==0:
            first_proxy=previous
    opened=completion(active,units,grid,dist,radii,weights)
    stats["terminal_added"]=len(opened-group_integrals(active,grid))
    stats["initial_copies"]=sum(copies)
    current_index={uid:i for i,(uid,_) in enumerate(active)}
    final_support=[[current_index[v] for v in s] for s in alive]
    k,b,_=coeff
    last_proxy=forecast([Q(1)]*len(active),final_support,active,weights,dist,
                        backup_caps(active,grid,dist,radii),radii,grid,k,b,Q(1),None)
    assert last_proxy<=first_proxy+local_slack
    assert sum(integral_cost(opened,weights,dist))<=last_proxy+2*kappa*j0
    return opened,trace,dict(stats)


def augment(initial,fees,dist,scale,comparator_f,comparator_c):
    m=len(fees)
    opened=set(initial)
    free={i for i,f in enumerate(fees) if f==0} - opened
    opened.update(free)
    events=[]
    while len(opened)<m:
        nearest=[min(row[i] for i in opened) for row in dist]
        candidates=[(sum(max(Q(0),d-row[i]) for d,row in zip(nearest,dist))/fees[i],i)
                    for i in range(m) if i not in opened]
        ratio,facility=max(candidates,key=lambda elem:(elem[0],-elem[1]))
        if ratio<=1:
            break
        assert not events or ratio<=events[-1][1]
        opened.add(facility)
        events.append((facility,ratio))
    points=sorted({Q(1),scale} | {r for _,r in events if 1<r<scale})
    coeff=sum(1-u/v for u,v in zip(points,points[1:]))
    assert scale*(1-coeff/(m+1))**(m+1)>=1
    f0,c0=integral_cost(initial,fees,dist)
    final=sum(integral_cost(opened,fees,dist))
    assert final<=f0+c0/scale+(1-1/scale)*comparator_c+coeff*comparator_f
    return opened,sorted(free),events


def solve(data,mode,grid,rounds):
    fees,site,dist,y,x,lp=from_json(data)
    m=len(fees)
    params=settings(m,mode,grid,rounds)
    result={"name":data.get("name","external"),"mode":mode,"parameters":params}
    if mode=="theorem-parameters":
        return result
    if not dist:
        result.update(opened=[],cost=0,exact_lp=0,exact_integer_opt=0)
        return result
    lower,upper,scale=threshold(m+1)
    reference_f=facility_cost(y,fees)
    reference_c=connection_cost(x,dist)
    weights=[scale*f for f in fees]
    base,trace,stats=deterministic_round(y,x,weights,site,dist,params)
    opened,free,events=augment(base,fees,dist,scale,reference_f,reference_c)
    f,c=integral_cost(opened,fees,dist)
    result.update(scale=scale,supplied_or_computed_y=y,comparator_f=reference_f,
                  comparator_c=reference_c,base=sorted(base),free_additions=free,
                  greedy_additions=events,opened=sorted(opened),opening=f,connection=c,
                  cost=f+c,pivots=trace,rounding_counts=stats,rho_interval=[lower,upper])
    if m<=12:
        optimum=min(sum(integral_cost(S,fees,dist))
                    for n in range(1,m+1) for S in combinations(range(m),n))
        assert f+c>=optimum
        result["exact_integer_opt"]=optimum
    if lp is not None:
        assert lp<=reference_f+reference_c and (m>12 or lp<=optimum)
        result["exact_lp"]=lp
        result["comparator_is_lp_optimal"]=(reference_f+reference_c==lp)
        result["observed_cost_over_lp"]=None if lp==0 else (f+c)/lp
        margin=Q(1,200*(m+1))
        if f+c<=(lower-margin)*lp:
            check="certified for this instance"
        elif f+c>(upper-margin)*lp:
            check="above the finite-size bound"
        else:
            check="root enclosure overlaps the bound"
        result["observed_finite_size_lp_test"]=check
        if mode=="theorem" and lp==reference_f+reference_c:
            assert check!="above the finite-size bound"
    return result


def line(name,locations,clients,fees,y):
    return {"name":name,"opening_cost":fees,"site_distance":[[abs(x-z) for z in locations] for x in locations],
            "client_distance":[[abs(x-z) for z in locations] for x in clients],"y":y}


def examples():
    yield {"name":"fractional triangle","opening_cost":[2,"9/4","7/4"],
           "site_distance":[[0,2,2],[2,0,2],[2,2,0]],
           "client_distance":[[1,1,3],[1,3,1],[3,1,1]]}
    yield line("two separated pairs",[0,2,100,102],[1,2,101,102],[8,1,12,0],["1/2"]*4)
    yield line("profitable augmentation",[0,3],[0,3],[1,2],[1,0])
    yield line("trimmed and free facilities",[0,4,9],[0,6,9],[4,0,5],[1,"1/1000",0])
    yield line("colocated zero optimum",[0,0,4],[0,0],[0,3,1],["1/2","1/2",0])
    # A kernel may be given an arbitrary comparator. This deliberately poor
    # one illustrates why the endpoint algorithm calls it with an LP optimum.
    yield line("deliberately nonoptimal comparator",[0,1],[1],[10,1],[1,0])


def main():
    parser=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--input",type=Path,help="JSON file with metrics and an optional LP comparator")
    parser.add_argument("--mode",choices=["diagnostic","theorem-parameters","theorem"],default="diagnostic")
    parser.add_argument("--grid",type=int,default=4,help="diagnostic grid denominator")
    parser.add_argument("--rounds",type=int,default=8,help="diagnostic number of clock steps")
    args=parser.parse_args()
    if args.grid<1 or args.rounds<1:
        parser.error("Grid and number of clock steps must be positive")
    cases=[json.loads(args.input.read_text(encoding="utf-8-sig"),parse_float=str)] if args.input else examples()
    results=[solve(data,args.mode,args.grid,args.rounds) for data in cases]
    print(json.dumps(results,default=str,indent=2))


if __name__=="__main__":
    main()

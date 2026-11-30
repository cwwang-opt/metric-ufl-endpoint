"""Exact finite tests for single-pivot erasure, martingales and conditional expectations.

Each sampled state is a metric on the line. All arithmetic is rational. The
printed drift residual uses rational Taylor coefficients with an explicit error
term that is charged in the comparison. These are finite tests of the rounding
argument and do not replace its all-size mathematical proof.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from math import factorial


def taper_marginals(locations, group, grid, taper):
    """Return target columns, with source marginals summing to grid."""
    n=len(group)
    columns=[]
    for i in range(n):
        distances=[abs(locations[group[j]]-locations[group[i]]) for j in range(n)]
        colocated=[j for j in range(n) if distances[j]==0]
        if len(colocated)>=grid:
            colocated.sort(key=lambda j: (group[j]!=group[i],j))
            keep=set(colocated[:grid])
            columns.append([Q(int(j in keep)) for j in range(n)])
            continue
        positive=sorted(set(d for d in distances if d))
        knots=sorted(set([Q(0)]+[(1-taper)/d for d in positive]+[Q(1)/d for d in positive]))

        def column(t):
            return [min(Q(1),max(Q(0),(1-t*d)/taper)) for d in distances]

        for low,high in reversed(list(zip(knots,knots[1:]))):
            left=sum(column(low)); right=sum(column(high))
            if left>=grid and right<=grid and left>right:
                t=low+(high-low)*(left-grid)/(left-right)
                marginal=column(t)
                assert sum(marginal)==grid
                columns.append(marginal)
                break
        else:
            raise AssertionError("infeasible taper column")
    return columns


def analytic_coefficients(x, degree=18):
    """A, B and B' with a uniform remainder smaller than 2/(degree+1)!."""
    coefficients=[(-x)**k/factorial(k) for k in range(degree+1)]
    a=3-2*sum(v/(k+1) for k,v in enumerate(coefficients))
    b=2*sum(v/(k+2) for k,v in enumerate(coefficients))
    bp=-2*sum(v/(k+3) for k,v in enumerate(coefficients))
    return a,b,bp,Q(2,factorial(degree+1))


def evaluate_joint(probabilities, all_alive, all_distances, caps, radii, group,
                   facility_fees, grid, pivot, a0, b, survival_weight):
    """Expected next-state charge for independent survival indicators."""
    mass=Q(1,grid)
    charge=sum(mass*facility_fees[g]*p for g,p in zip(group,probabilities))
    charge+=facility_fees[group[pivot]]
    for alive,distances,cap,radius in zip(all_alive,all_distances,caps,radii):
        cap=min(cap,distances[pivot])
        first_y=sum(mass*probabilities[i] for i in alive)
        first_v=sum(mass*probabilities[i]*distances[i] for i in alive)
        covariance=sum(mass*mass*distances[i]*probabilities[i]*(1-probabilities[i]) for i in alive)
        charge+=(a0+b*first_y)*first_v+b*covariance+(1-first_y)*cap
        charge+=survival_weight*5*radius*first_y
    return charge


def all_binary_outcomes(probabilities):
    free=[i for i,p in enumerate(probabilities) if 0<p<1]
    for bits in product((0,1),repeat=len(free)):
        outcome=list(probabilities)
        weight=Q(1)
        for i,bit in zip(free,bits):
            weight*=probabilities[i] if bit else 1-probabilities[i]
            outcome[i]=Q(bit)
        yield outcome,weight


def actual_charge(bits, alive_sets, distances, caps, radii, group,
                  facility_fees, grid, pivot, a0, b, survival_weight):
    """Compute an integral-outcome charge without using any moment formula."""
    remaining=Counter(group[i] for i,bit in enumerate(bits) if bit)
    assert remaining[group[pivot]]==0
    remaining[group[pivot]]=grid
    total=sum(Q(count,grid)*facility_fees[g] for g,count in remaining.items())
    for alive,row,cap,radius in zip(alive_sets,distances,caps,radii):
        remaining_alive=[i for i in alive if bits[i]]
        y=Q(len(remaining_alive),grid)
        v=Q(sum(row[i] for i in remaining_alive),grid)
        new_cap=min(cap,min(row[i] for i in range(len(bits)) if group[i]==group[pivot]))
        total+=(a0+b*y)*v+(1-y)*new_cap+survival_weight*5*radius*y
    return total


def verify_state(locations,counts,grid,clients,fees,x,partial,stats):
    groups=[g for g,num in enumerate(counts) for _ in range(num)]
    n=len(groups)
    a,b,bp,analytic_error=analytic_coefficients(x)
    taper=min(Q(1,2),b/2)
    zeta=Q(1,100000)
    assert analytic_error < zeta
    q=taper_marginals(locations,groups,grid,taper)
    for i in range(n):
        assert sum(q[i])==grid
        assert all(q[i][j]==1 for j in range(n) if groups[j]==groups[i])
    distances=[[abs(c-locations[h]) for h in groups] for c in clients]
    all_s=[sorted(range(n),key=row.__getitem__)[:grid] for row in distances]
    radii=[max(row[i] for i in s) for row,s in zip(distances,all_s)]
    if partial:
        all_s=[s[1:] if k%2==0 else s[::2] for k,s in enumerate(all_s)]
    integral=[j for j,num in enumerate(counts) if num==grid]
    caps=[min([5*r]+[abs(c-locations[j]) for j in integral]) for c,r in zip(clients,radii)]
    masses=[Q(len(s),grid) for s in all_s]
    copy_mass=Q(1,grid)
    values=[copy_mass*sum(row[i] for i in s) for row,s in zip(distances,all_s)]
    fixed=[a+b*(y-x) for y in masses]
    initial=[u*v+(1-y)*cap for u,v,y,cap in zip(fixed,values,masses,caps)]
    dot=[-x*(y-x)*bp*v for y,v in zip(masses,values)]
    generated=[Q(0) for _ in clients]
    marginal_delta=[Q(0) for _ in counts]
    for pivot in range(n):
        survival=[1-column[pivot] for column in q]
        # After an alive pivot, the analytic rule retains the cheaper surviving
        # copies. A pivot outside the virtual alive set imposes no cost filter.
        eligible=[[i for i in s if pivot not in s or fixed[j]*distances[j][i]<distances[j][pivot]]
                  for j,s in enumerate(all_s)]
        for j,(s,row,cap) in enumerate(zip(eligible,distances,caps)):
            ey=copy_mass*sum(survival[i] for i in s)
            ev=copy_mass*sum(survival[i]*row[i] for i in s)
            covariance=copy_mass**2*sum(row[i]*survival[i]*(1-survival[i]) for i in s)
            ef=(a+b*(ey-x))*ev+b*covariance+(1-ey)*min(cap,row[pivot])
            generated[j]+=(ef-initial[j])/grid
        for j in range(len(counts)):
            survivors=sum(survival[i] for i,g in enumerate(groups) if g==j)
            marginal_delta[j]+=copy_mass*(survivors*copy_mass+int(groups[pivot]==j)-Q(counts[j],grid))
        args=(eligible,distances,caps,radii,groups,fees,grid,pivot,Q(17,15),Q(3,5),Q(7,19))
        # Direct full enumeration uses only actual, binary next states.
        direct=Q(0); sum_p=Q(0)
        for outcome,p in all_binary_outcomes(survival):
            direct+=p*actual_charge(outcome,*args)
            sum_p+=p
            stats["outcomes"]+=1
        expected=evaluate_joint(survival,*args)
        assert sum_p==1 and direct==expected
        conditional=list(survival)
        previous=expected
        for i,p in enumerate(survival):
            if 0<p<1:
                conditional[i]=Q(0); v0=evaluate_joint(conditional,*args)
                conditional[i]=Q(1); v1=evaluate_joint(conditional,*args)
                assert (1-p)*v0+p*v1==previous
                bit=int(v1<v0); conditional[i]=Q(bit)
                previous=min(v0,v1)
                stats["bit_decisions"]+=1
        assert previous==evaluate_joint(conditional,*args)<=expected
        stats["pivots"]+=1
    assert all(u==0 for u in marginal_delta)
    for derivative,gen,v,r in zip(dot,generated,values,radii):
        # Perturbation of the proxy coefficients and the keep/discard rule
        # is far below the explicitly positive tolerance below, even when the
        # local ideal upper bound happens to be an equality.
        tolerance=analytic_error*(50+20*n)*(1+r)
        assert isinstance(derivative,Q) and isinstance(gen,Q) and isinstance(v,Q)
        assert derivative+gen <= (b/grid+12*zeta)*v+tolerance
        stats["ideal_drift_checks"]+=1
    stats["states"]+=1


def main():
    stats=Counter()
    for locations,counts,grid,clients,fees in [
        ([0,2,5,8],[2,1,2,1],3,[1,3,7],[2,0,9,4]),
        ([0,3,7,10],[1,2,2,2],4,[1,4,9],[0,5,1,3]),
        ([0,0,3,8],[1,3,2,1],3,[0,1,3,6],[4,0,2,8]),
        ([1,4,9],[1,1,1],3,[4,6,7],[3,1,5]),
        ([0,2,4,6],[2,3,2,1],3,[0,2,5],[4,1,5,9]),
    ]:
        for x in [Q(1),Q(1,3),Q(2,3),Q(1,10)]:
            for partial in [False,True]:
                verify_state(locations,counts,grid,clients,fees,x,partial,stats)
    for key,value in sorted(stats.items()): print(key,value)
    assert stats["bit_decisions"]>0


if __name__=="__main__":
    main()

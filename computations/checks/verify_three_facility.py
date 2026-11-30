"""Exact vertex and rational LP dual checks for the three-facility UFL gap.

SciPy only proposes the dual witnesses. Every reported upper bound is checked
with fractions.Fraction. Rational midpoint demands supply matching lower bounds.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import gcd
import argparse


def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def intersections(planes):
    for (n1,b1),(n2,b2),(n3,b3) in combinations(planes,3):
        v1,v2,v3=cross(n2,n3),cross(n3,n1),cross(n1,n2)
        det=dot(n1,v1)
        if det!=0:
            yield tuple(Q(b1*v1[i]+b2*v2[i]+b3*v3[i],det) for i in range(3))


def unique_half_fractional():
    planes=[(p,1) for p in product((0,1),repeat=3) if any(p)]
    planes += [(p,0) for p,_ in planes if sum(p)==1]
    vertices={y for y in intersections(planes) if min(y)>=0 and max(y)<=1 and sum(y)>=1}
    assert len(vertices)==8
    assert {p for p in vertices if any(x.denominator>1 for x in p)}=={(Q(1,2),)*3}
    print("Opening polyhedral partition: 8 feasible vertices, 1 nonintegral.")


def complete_customer_catalogue(sides):
    # All three fixed distances from a new customer to the sites must satisfy
    # |r_i-r_k|<=d_ik<=r_i+r_k. Intersect this polyhedron with the arrangement
    # r_i=r_k on which both half-point and integer service costs are linear.
    planes=[((1,0,0),0),((0,1,0),0),((0,0,1),0)]
    pairs=[]
    for i,j in combinations(range(3),2):
        d=sides[3-i-j]; pairs.append((i,j,d))
        ds=tuple(int(k in (i,j)) for k in range(3))
        dm=tuple(int(k==i)-int(k==j) for k in range(3))
        planes.extend([(ds,d),(dm,d),(dm,-d),(dm,0)])
    def feasible(r):
        return min(r)>=0 and all(abs(r[i]-r[j])<=d<=r[i]+r[j] for i,j,d in pairs)
    return sorted({r for r in intersections(planes) if feasible(r)})


subsets=[s for k in (1,2,3) for s in combinations(range(3),k)]


def customer_row(r):
    return [min(r[i] for i in s) for s in subsets], sum(sorted(r)[:2])/2


def check_shape(sides):
    from scipy.optimize import linprog
    types=complete_customer_catalogue(sides)
    rows=[([Q(i in s) for s in subsets],Q(1,2)) for i in range(3)]
    rows += [customer_row(r) for r in types]
    # The only recession direction of every ordering cell is the constant
    # vector. Its row has unit service cost in every feasible solution.
    rows += [([Q(1) for s in subsets],Q(1))]
    shortest=[min(d for j,d in enumerate(sides) if i!=j) for i in range(3)]
    shape=sum(Q(d,s) for d,s in zip(sides,shortest))
    bound=1+1/(3+shape)
    excess=bound-1
    singleton=[excess*Q(d,2*s) for d,s in zip(sides,shortest)]
    explicit=[singleton[s[0]] if len(s)==1 else
              singleton[3-s[0]-s[1]]+excess if len(s)==2 else Q(0) for s in subsets]
    assert min(explicit)>=0 and sum(explicit)==1
    assert all(dot(explicit,v)<=bound*rhs for v,rhs in rows)
    lp=linprog([0]*7+[1], A_ub=[[float(a) for a in v]+[-float(rhs)] for v,rhs in rows],
               b_ub=[0]*len(rows),A_eq=[[1]*7+[0]],b_eq=[1],
               bounds=[(0,None)]*8,method="highs")
    assert lp.success
    weights=[Q(float(t)).limit_denominator(10**7) for t in lp.x[:7]]
    assert min(weights)>=0 and sum(weights)==1,(sides,weights)
    assert all(dot(weights,v)<=bound*rhs for v,rhs in rows),(sides,weights)
    # Three rational midpoint types attain the bound under unit fees. Replacing
    # rational multiplicities by integral copies and scaling fees gives the same ratio.
    pool=[]
    for i,d in enumerate(sides):
        r=tuple(Q(d,2)+(shortest[i] if k==i else 0) for k in range(3))
        assert r in types
        pool.append((r,Q(1,shortest[i])))
    half=Q(3,2)+sum(w*customer_row(r)[1] for r,w in pool)
    integral=min(len(s)+sum(w*min(r[i] for i in s) for r,w in pool) for s in subsets)
    assert integral/half==bound
    return len(types),bound,weights


def run(max_side):
    unique_half_fractional()
    shapes=[]; types=0; examples=[]
    for sides in combinations_with_replacement(range(1,max_side+1),3):
        if sides[2]>sides[0]+sides[1] or gcd(*sides)!=1:
            continue
        n,r,p=check_shape(sides)
        types+=n; shapes.append((r,sides))
        if sides in ((1,1,1),(1,2,3),(2,3,4)):
            examples.append((sides,r,p))
    assert max(shapes)[0]==Q(7,6)
    print(f"{len(shapes)} primitive triangle shapes, {types} exact customer-polyhedron vertices.")
    print("Each shape: all cells, all demand mixtures and nonnegative fees, including heterogeneity.")
    print("Largest exact ratio:",max(shapes))
    for sides,r,p in examples:
        print("sides",sides,"exact ratio",r,"dual mixture",*[str(x) for x in p])


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--max-side",type=int,default=12)
    run(cli.parse_args().max_side)

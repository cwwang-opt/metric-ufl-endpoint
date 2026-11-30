"""Independent exact checks for the metric k-median scalar appendix.

Pass certificates.tex from the build/sections directory of the
The-Approximation-Threshold-for-Metric-k-Median-September-24-2026 preprint.
The verification uses no network and only Python's standard library.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
import re


class Poly(tuple):
    def __new__(cls, terms):
        if isinstance(terms, (int, Q)):
            terms = [terms]
        v = [Q(k) for k in terms]
        while v and v[-1] == 0:
            v.pop()
        return super().__new__(cls, v)

    def at(self, i):
        return self[i] if i < len(self) else Q()

    def __add__(self, other):
        b = Poly(other)
        return Poly(self.at(i)+b.at(i) for i in range(max(len(self), len(b))))

    __radd__ = __add__

    def __neg__(self):
        return Poly(-v for v in self)

    def __sub__(self, other):
        return self+-Poly(other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        other = Poly(other)
        r = [Q() for _ in range(len(self)+len(other))]
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                r[i+j] += a*b
        return Poly(r)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        acc = Poly(1)
        for j in range(n):
            acc = acc*self
        return acc

    def evaluate(self, x):
        t = Q()
        for v in reversed(self):
            t = t*x+v
        return t


X=Poly([0,1])
x=1-X
p=Poly(".26424112 .16053514 .05751895 .01313705 .00456774".split())
v=Poly("1.73575888 -.52832269 -.16191093 -.03442938 -.01109588".split())
k=Poly(".0767 .0564 .0142 .0246".split())
H0=Poly([".394",0,"-.42",".04"])
sigma=Q(".0002")


def prove_interpolation():
    errp,errv=Q(),Q()
    for i in range(5):
        u=Q(i,4)
        t=1-u
        for order in (12,13):
            p0=sum((-t)**j/(factorial(j)*(j+2)) for j in range(order+1))
            a0=3-2*sum((-t)**j/(factorial(j)*(j+1)) for j in range(order+1))
            errp=max(errp,abs(p0-p.evaluate(u)))
            errv=max(errv,abs(a0-v.evaluate(u)))
    assert errp<Q("2.343560e-9") and errv<Q("2.344324e-9")
    assert Q(512,3)*Q("4e-9")+Q(".0045")/840<Q(".0000075")
    assert Q(512,3)*Q("4e-9")+Q(".0045")/360<Q(".000015")
    print("Verified rational nodal enclosures at 5 points")


def first_polys(s):
    c=1-s*p; N=c-(1-s)*k; l=c+1-v+s*p*x
    d=Q(".52" if s==0 else ".4")
    h=Q("1.6")+Q(".4")*d
    u0=d/h; u1=(2-s)*(1+d)/(2*h)
    def Q0(W):
        return N-d*v+p*W*(h*W-2*d)
    Y=N-p*((2-s)*x+Q((2-s)**2)/Q("6.4"))
    Yp=N+p*(Q("1.6")*X**2-2)
    return {
        "T_k":4*k-(p+Q(".0000075"))*(1+k)**2,
        "T_1":1-p-Q("1.12")*p*(1+x)+Q(".4")*p**2*X*(1+x),
        "T_2":((1-p)**2-Q(".38")*p*X+p*x)*(1+x)-2*x*(1-p),
        "Q_0(u_0)":Q0(u0),"Q_0(X)":Q0(X),
        "Q_1":N-(2-s)*p*x-d*(c*p-l)-h*p*u1**2,
        "Y-H_0":Y-H0,"Y-.25":Y-Q(".25"),
        "Y'+.52k-H_0":Yp+Q(".52")*k-H0,"Y'-.25":Yp-Q(".25")
    },u0


def interpolation_weights(xs):
    weights=[]
    for i,a in enumerate(xs):
        f=Poly(1)
        for j,b in enumerate(xs):
            if j!=i:
                f=f*Poly([-b,1])*(1/(a-b))
        weights.append(f)
    return weights


def second_polys(s,i):
    c=1-s*p; N=c-(1-s)*k; l=c+1-v+s*p*x; j=c*(H0 if s==0 else Q(".25"))
    # Reconstruct B directly from the scalar inequality by evaluating on a
    # 3 by 4 rational grid in (r,eta); coefficients continue to be polynomials in X.
    rs=[Q(t,2) for t in range(3)]
    etas=[Q(t,3) for t in range(4)]
    basis_r,basis_eta=interpolation_weights(rs),interpolation_weights(etas)
    br=[]
    for rr in rs:
        coeff=Poly(0)
        for h,eta in enumerate(etas):
            w=X*eta
            val=((j-(2-s)*p*(x+w))*rr+Q("1.6")*p*w**2)*((1-rr)*(v+2*p*w)+c*p*rr)
            val+=(N-j*rr)*((l-(2-s)*p*w)*rr+Q(".4")*p*w**2)-sigma*(rr+w**2)
            wi=sum(basis_eta[h].at(h0)*Q(comb(i,h0),comb(3,h0)) for h0 in range(i+1))
            coeff+=val*wi
        br.append(coeff)
    b0,b1,b2=[sum(t*L.at(h0) for t,L in zip(br,basis_r)) for h0 in range(3)]
    return {"B_0":b0, "B_1":b1, "B_2":b2,"B_1+B_2":b1+b2,
            "D'":4*b0*b2-b1**2,"S'":b0+b1+b2,"B_0-B_2":b0-b2}


def read_rows(section):
    for line in section.splitlines():
        if "&$(" not in line and "&$\\begin{gathered}(" not in line:
            continue
        line=line.replace("\\begin{gathered}","").replace("\\end{gathered}","").replace("\\\\","").replace("$","")
        yield [part.strip() for part in line.split("&")]


def bernstein(scale,short,lo,hi):
    return [sum(Q(comb(m,h),comb(6,h))*(hi-lo)**h*sum(
        q*comb(j,h)*lo**(j-h) for j,q in enumerate(short) if j>=h)
        for h in range(m+1))/scale for m in range(7)]


def check_row(T, ep, a, vector, claim, u0=None):
    scale=10**int(a)
    lam=[int(v) for v in vector.strip("()").split(",")]
    n=len(lam)-1
    assert all(scale*T.at(j)>=lam[j] for j in range(n))
    assert scale*sum(min(0,c) for c in T[n:])>=lam[-1]
    ends=[u0 if s=="u_0" else Q(s) for s in ep.split(",")]
    vals=[w for lo,hi in zip(ends,ends[1:]) for w in bernstein(scale,lam,lo,hi)]
    low=min(vals)
    assert low>=Q(claim,10**6)
    return low


def run(path):
    prove_interpolation()
    data=path.read_bytes()
    print("Source SHA256:", sha256(data).hexdigest())
    src=data.decode("utf8")
    tab1,tab2=re.findall(r"\\begin\{longtable\}(.*?)\\end\{longtable\}",src,re.S)
    claims1=(114,20000,10000,10000,390000,40000,33818,2743,15000,80000,3625,31250,356,21250)
    claims2=(10000,10000,90000,3050,78500,171,710,89250,60,50000,80000,40000,40000,1600,66000,3560,4590,69000,2518,30000,52656)
    rows1,rows2=list(read_rows(tab1)),list(read_rows(tab2))
    assert len(rows1)==len(claims1) and len(rows2)==len(claims2)
    first=[]
    for (t,s,ep,a,vec),cl in zip(rows1,claims1):
        pols,u0=first_polys(int(s) if s!="--" else 0)
        first.append(check_row(pols[t],ep,a,vec,cl,u0))
    second=[]; checks=0
    pols={(s,i):second_polys(s,i) for s in (0,1) for i in range(4)}
    for (s,iset,ep,t,a,vec),cl in zip(rows2,claims2):
        for i in map(int,iset.split(",")):
            second.append(check_row(pols[int(s),i][t],ep,a,vec,cl))
            checks+=1
    degrees=[[-1,9,9],[-1,10,10],[10,10,10],[11,11,9],
             [-1,9,13],[-1,10,13],[10,14,13],[11,14,12]]
    for entry,deg in zip(pols.values(),degrees):
        assert [len(entry["B_"+str(i)])-1 for i in range(3)]==deg
    blocks={(0,2):(6,20,[-930,-11,-1,0,0]),(0,3):(6,22,[-1070,-180,-2,-1,0]),
            (1,2):(4,28,[-1312,-18,-1,-1,-1]),(1,3):(4,28,[-8240,-1560,-29,-1,-1])}
    for si,(start,degree,bounds) in blocks.items():
        D=pols[si]["D'"]; assert len(D)==degree+1
        for block,bound in enumerate(bounds):
            a=start+5*block
            assert 10000*sum(min(0,c) for c in D[a:a+5])>=bound
    assert first[0]==Q(73,640000) and first[12]==Q(27341,76800000)
    assert min(second)==Q(193875074979,3200000000000000)
    print("Table 1:", len(first), "polynomial and Bernstein checks. Minimum:",min(first))
    print("Table 2:", len(rows2),"rows,",checks,"polynomial and Bernstein checks. Minimum:",min(second))
    print("Verified all 24 degrees of B polynomials, all 4 discriminant degrees and all 20 negative-tail bounds.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("appendix", nargs="?", type=Path, default=Path(__file__).with_name("certificates.tex"))
    run(parser.parse_args().appendix)

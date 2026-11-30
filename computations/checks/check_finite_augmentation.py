"""以有理數驗證有限設施數的貪婪增廣界。執行時僅需 Python 標準函式庫。"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def exp_interval(x,tol):
    assert Q(0)<=x<=2
    value=Q(1); term=Q(1); k=0
    while True:
        k+=1
        term*=x/k; value+=term
        if k+2>x:
            tail=(term*x/(k+1))/(1-x/(k+2))
            if tail < tol:
                return value,value+tail


def root_interval(tol):
    lo,hi=Q(46,100),Q(47,100)
    # z e^(1+z)=2，函數嚴格遞增。
    assert lo*exp_interval(1+lo,Q(1,10000))[1]<2
    assert hi*exp_interval(1+hi,Q(1,10000))[0]>2
    while hi-lo>tol:
        mid=(lo+hi)/2
        prec=tol
        while True:
            e0,e1=exp_interval(1+mid,prec)
            if mid*e0>2:
                hi=mid; break
            if mid*e1<2:
                lo=mid; break
            # 若實際值非常接近，亦可利用導數 >1 的殘差區間縮窄，保證終止。
            if max(abs(mid*e0-2),abs(mid*e1-2))<tol/3:
                return max(lo,mid-tol/3),min(hi,mid+tol/3)
            prec/=2
    return lo,hi


def check_endpoints():
    for K in list(range(1,65))+[127,256,511,1024]:
        eta=Q(1,1000*K)
        z0,z1=root_interval(eta/10)
        # 選擇可實作的有理放大倍率，並直接核對其充分上下界。
        delta=exp_interval(z0+Q(35,1000*K),eta/10)[0]
        assert delta>exp_interval(z1+Q(3,100*K),eta/10)[1]
        assert delta<exp_interval(z0+Q(4,100*K),eta/10)[0]
        assert delta*(1-(z0-eta)/K)**K < 1
        assert 2/exp_interval(Q(1),eta/10)[0]+eta < delta*z0
    # 所有 K 的純有理充分條件。分析上使用 1−exp(−u) ≤ u−u²/3，
    # 及 1−exp(−u) ≥ u/2，兩式均在 0≤u≤1 成立。
    assert Q(1,1000)+Q(4,100)<Q(46,100)**2/3
    assert Q(1,1000)<Q(46,100)*Q(3,100)/2
    print("endpoint_interval_checks",68)


def lcm(a,b):
    return a*b//gcd(a,b)


@lru_cache(None)
def fractional_vertices(m):
    """取所有設施開設量分割細胞的頂點，含任意可行顧客分派的最佳反例。"""
    # 對固定 y，最便宜的 x 為就近取得一單位開設量。其線性公式變化處是子集合和等於一。
    hyperplanes = [(tuple(int(i==j) for i in range(m)), 0) for j in range(m)]
    hyperplanes += [(v,1) for v in product(range(2), repeat=m) if any(v)]
    vertices=set()
    for system in combinations(hyperplanes,m):
        rows=[list(map(Q,vec)) + [Q(rhs)] for vec,rhs in system]
        for k in range(m):
            pivot=next((i for i in range(k,m) if rows[i][k]),None)
            if pivot is None:
                break
            rows[k],rows[pivot]=rows[pivot],rows[k]
            scale=rows[k][k]
            rows[k]=[v/scale for v in rows[k]]
            for i in range(m):
                if i!=k and rows[i][k]:
                    s=rows[i][k]
                    rows[i]=[u-s*v for u,v in zip(rows[i],rows[k])]
        else:
            y=tuple(row[-1] for row in rows)
            if min(y)>=0 and max(y)<=1 and sum(y)>=1:
                vertices.add(y)
    assert len(vertices)>=2**m-1
    assert all(tuple(Q(i+1==j) for i in range(m)) in vertices for j in range(1,m+1))
    return sorted(vertices)


def exhaustive_metric_three():
    for a,b,c in product(range(1,4), repeat=3):
        if 2*max(a,b,c)<=a+b+c:
            yield ((0,a,b),(a,0,c),(b,c,0))


def test_metrics(m):
    if m==3:
        yield from exhaustive_metric_three()
        # 顧客不與設施重合，含多個等距及同距離排序的情形。
        yield ((1,1,1),(3,1,2),(2,3,1))
        # 在距離一與三的二分度量中，顧客與設施均可各自互距二。
        yield ((1,1,3),(3,1,1),(1,3,1))
        return
    yield tuple(tuple(abs(x-y) for y in (0,2,5,10)) for x in (0,1,4,8,10))
    yield ((1,1,3,3),(1,3,1,3),(1,3,3,1),(3,1,1,3),(3,1,3,1),(3,3,1,1))
    yield ((0,2,2,2),(2,0,2,2),(2,2,0,2),(2,2,2,0))
    yield ((1,3,3,3),(3,1,3,3),(3,3,1,3),(3,3,3,1))
    yield tuple(tuple(abs(x-y) for y in (0,3,10,30)) for x in (1,4,12,29,30))


def connection_profile(distances):
    m=len(distances[0])
    vertices=fractional_vertices(m)
    denominator=1
    for y in vertices:
        for value in y:
            denominator=lcm(denominator,value.denominator)
    integer_y=[[int(v*denominator) for v in y] for y in vertices]
    nearest_orders=[sorted(range(m),key=row.__getitem__) for row in distances]
    connection=[]
    for y in integer_y:
        c=0
        for row,order in zip(distances,nearest_orders):
            remaining=denominator
            for i in order:
                amount=min(remaining,y[i])
                c+=amount*row[i]
                remaining-=amount
            assert remaining==0
        connection.append(c)
    integral_cost={s:sum(min(row[i] for i in range(m) if (s>>i)&1) for row in distances)
                   for s in range(1,2**m)}
    return denominator,integer_y,connection,integral_cost


def all_chains(s,cost,fees,previous=None,events=()):
    """枚舉正增益比所有最大值並列時的選擇。"""
    candidates=[(Q(cost[s]-cost[s|1<<i],fee),i) for i,fee in enumerate(fees) if not ((s>>i)&1)]
    r=max((pair[0] for pair in candidates),default=Q(0))
    if previous is not None: assert r<=previous
    if r<=1:
        yield s,events
        return
    for gain,i in candidates:
        if gain==r:
            yield from all_chains(s|1<<i,cost,fees,r,events+(r,))


def check_case(fees,profile,stats,deltas):
    den,ys,cs,integral=profile
    m=len(fees)
    free=sum(1<<i for i,p in enumerate(fees) if p==0)
    fs=[sum(a*b for a,b in zip(y,fees)) for y in ys]
    facility={s:sum(p for i,p in enumerate(fees) if (s>>i)&1) for s in integral}
    for initial in integral:
        start=initial|free
        for final,events in all_chains(start,integral,fees):
            stats["chains"]+=1
            stats["multiple_equal_ratios"]+=int(len(events)>len(set(events)))
            for delta in deltas:
                endpoints=sorted(set([Q(1),delta]+[r for r in events if 1<r<delta]))
                exact=sum((1-u/v for u,v in zip(endpoints,endpoints[1:])),Q(0))
                K=m+1
                assert (1-exact/K)**K*delta >=1   # 開設係數的幾何平均界，等價有理不等式
                stats["three_or_more_pieces"]+=int(len(endpoints)>=4)
                stats["two_pieces"]+=int(len(endpoints)==3)
                stats["endpoint_ties"]+=int(delta in events)
                # 檢驗 F1+C1−F0−C0/δ ≤ (1−1/δ)C* + exact F*。
                # 整數叉乘一次檢驗整個分割細胞的所有頂點。
                lhs=Q(facility[final]+integral[final]-facility[initial])-Q(integral[initial])/delta
                wt=1-1/delta
                shared=lcm(exact.denominator,wt.denominator)
                shared=lcm(shared,lhs.denominator)
                ia=int(exact*shared); ib=int(wt*shared); threshold=int(lhs*shared)*den
                assert min(ia*f+ib*c for f,c in zip(fs,cs))>=threshold
                stats["tests"]+=1; stats["vertex_comparisons"]+=len(ys)


def run():
    check_endpoints()
    stats=Counter()
    deltas=[Q(1),Q(11,10),Q(3,2),Q(2),Q(3),Q(5)]
    for m in (3,4):
        print("facilities",m,"vertices",len(fractional_vertices(m)),flush=True)
        for dist in test_metrics(m):
            profile=connection_profile(dist)
            for p in product((0,1,3),repeat=m):
                check_case(p,profile,stats,deltas)
                stats["instances"]+=1
    assert all(stats[k]>0 for k in ("multiple_equal_ratios","three_or_more_pieces","two_pieces","endpoint_ties"))
    for k in sorted(stats): print(k,stats[k])
    return stats


if __name__=="__main__":
    run()

"""Exhaust tiny single-pivot paths; check physical backup, completion, and fees."""
from collections import Counter
from fractions import Fraction as Q

from check_single_pivot import all_binary_outcomes, taper_marginals


def run(locations, counts, delta, clients, fees, depth, stats):
    initial_groups=[group for group,count in enumerate(counts) for _ in range(count)]
    original=tuple(enumerate(initial_groups))
    initial_units=[]
    radii=[]
    for point in clients:
        distances=[abs(point-locations[group]) for group in initial_groups]
        unit=sorted(range(len(original)),key=distances.__getitem__)[:delta]
        initial_units.append(set(unit))
        radii.append(max(distances[i] for i in unit))
    ell=Q(1,len(locations)+2)

    def visit(active, next_id, level, previous_integral):
        groups=[group for _,group in active]
        active_ids={i for i,_ in active}
        group_sizes=Counter(groups)
        integral={group for group,n in group_sizes.items() if n==delta}
        assert integral.issuperset(previous_integral)
        assert len(active)>=delta and max(group_sizes.values())<=delta
        mass_cost=Q(sum(fees[group] for group in groups),delta)
        accepted=set()
        opened=set(integral)
        accepted_count=0
        for j in sorted(range(len(clients)),key=radii.__getitem__):
            point,r=clients[j],radii[j]
            backup=any(abs(locations[i]-point)<=5*r for i in integral)
            if not initial_units[j].issubset(active_ids):
                assert backup
                stats["lost_original_backups"]+=1
            if backup:
                continue
            ball={i for i in group_sizes if abs(locations[i]-point)<=r}
            assert sum(group_sizes[i] for i in ball)>=delta
            assert not (integral & ball)
            if ball & accepted:
                stats["skipped_overlaps"]+=1
            else:
                cheapest=min(ball,key=lambda i:(fees[i],i))
                assert fees[cheapest]<=Q(sum(fees[i]*group_sizes[i] for i in ball),delta)
                opened.add(cheapest)
                accepted.update(ball)
                accepted_count+=1
        assert opened and sum(fees[i] for i in opened)<=mass_cost
        assert all(min(abs(clients[j]-locations[i]) for i in opened)<=5*r
                   for j,r in enumerate(radii))
        stats["completions"]+=1
        stats["multiple_balls"]+=int(accepted_count>=2)
        if level==depth:
            return
        columns=taper_marginals(locations,groups,delta,Q(1,3))
        idle=1-ell*Q(len(active),delta)
        expected=[idle*group_sizes[i] for i in range(len(locations))]
        total=idle
        unique_states={}
        for h,group in enumerate(groups):
            probabilities=[1-column[h] for column in columns]
            for bits,conditional_weight in all_binary_outcomes(probabilities):
                child=tuple(item for item,bit in zip(active,bits) if bit)
                assert all(g!=group for _,g in child)
                child+=tuple((next_id+i,group) for i in range(delta))
                nc=Counter(g for _,g in child)
                w=conditional_weight*ell/delta
                for i in range(len(locations)):
                    expected[i]+=w*nc[i]
                total+=w
                unique_states[child]=next_id+delta
                stats["physical_branches"]+=1
        assert total==1 and all(expected[i]==group_sizes[i] for i in range(len(locations)))
        stats["martingale_nodes"]+=1
        # Idle transitions keep the state. For the time-invariant taper in
        # this test, all shorter paths have already been checked.
        for state,new_next_id in unique_states.items():
            visit(state,new_next_id,level+1,integral)

    visit(original,len(original),0,set())


def main():
    stats=Counter()
    for instance in [
        ([0,2,100,102],[1,1,1,1],2,[1,2,101,102],[8,1,12,0],3),
        ([0,2,4,6],[2,1,1,2],3,[1,2,3,5],[0,3,7,2],3),
        ([0,0,3,6],[2,1,2,2],3,[0,2,3,6],[9,1,0,2],3),
        ([0,2,5,8],[2,1,2,1],3,[1,3,7],[2,0,9,4],3),
        ([0,2,4,6],[2,3,2,1],3,[0,2,5],[4,1,5,9],3),
        ([0,2,20,21],[1,1,1,1],4,[1,2,15],[2,1,6,0],2),
    ]:
        run(*instance,stats)
    for key,count in sorted(stats.items()):
        print(key,count)
    assert all(stats[key]>0 for key in ("lost_original_backups","multiple_balls","skipped_overlaps"))


if __name__=="__main__":
    main()

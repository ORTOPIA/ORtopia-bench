"""Independent clock-forward state enumeration, with exact original-scale arithmetic."""
import argparse,json
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from itertools import combinations,permutations
from collections import defaultdict,Counter
def quant(x):
    z=Fraction(str(x))*8
    if z.denominator!=1:raise ValueError('time must be an exact multiple of an eighth')
    return z.numerator
def solve(instance):
    att=instance['orders'];tr=instance['travel_times'];types=att['food_type']
    r={i:quant(v) for i,v in att['placement_time'].items()};cap=instance['operation_horizon'];promise=quant(instance['delivery_promise'])
    trip={i:quant(tr['0'][i])+quant(tr[i]['0']) for i in r}
    food={i:types[i] for i in r};F=Fraction
    histories={tuple(h['orders']):F(h['probability']['numerator'],h['probability']['denominator']) for h in instance['stochastic_information']['histories']}
    grouped=defaultdict(list)
    for p in histories:grouped[tuple(i for i in p if r[i]<8)].append(p)
    counts=Counter()
    @lru_cache(None)
    def leaf(p,frozen):
        @lru_cache(None)
        def at(d,remaining,a,b):
            counts['period_states']+=1
            if not remaining:return 0
            if d>=cap:return None
            available=[j for j,k in enumerate((a,b)) if 8*d>=k]
            possible=tuple(i for i in remaining if r[i]<=8*(d-1) and 8*d+trip[i]<=8*cap)
            candidates=(frozen,) if d==2 else (sub for n in range(min(2,len(possible))+1) for sub in combinations(possible,n))
            best=None
            for load in candidates:
                if len(load)>len(available) or not set(load)<=set(possible) or len({food[i] for i in load})!=len(load):continue
                for vans in permutations(available,len(load)):
                    nx=[a,b]
                    for i,v in zip(load,vans):nx[v]=8*d+trip[i]
                    # Future costs depend only on the two availability times, up to vehicle exchange.
                    nx.sort();after=tuple(i for i in remaining if i not in load)
                    if after and nx[0]>8*(cap-1):continue
                    v=at(d+1,after,*nx)
                    if v is not None:
                        cost=sum(max(0,8*d-r[i]-promise) for i in load)+v
                        if best is None or cost<best:best=cost
            return best
        return at(2,p,0,0)
    values={};perfect=F(0);true=F(0)
    for known,ps in grouped.items():
        conditional={};perfect_branch=F(0);allcosts=defaultdict(list)
        for n in range(0,min(2,len(known))+1):
            for frozen in combinations(known,n):
                if len({food[i] for i in frozen})<n:continue
                costs={p:leaf(p,frozen) for p in ps}
                for p,c in costs.items():
                    if c is not None:allcosts[p].append(c)
                if all(c is not None for c in costs.values()):conditional['|'.join(sorted(frozen)) or '(idle)']=sum(histories[p]*c/8 for p,c in costs.items())
        nonanticipative=min(conditional.values());perfect_branch=sum(histories[p]*min(allcosts[p])/8 for p in ps)
        true+=nonanticipative;perfect+=perfect_branch
        values['|'.join(known) or '(empty)']={'all_commitments':{k:str(v) for k,v in conditional.items()},'joint_minimum':str(nonanticipative),'leafwise_minimum':str(perfect_branch)}
    return {'objective':str(true),'clairvoyant':str(perfect),'gap':str(true-perfect),'groups':values,'states':counts['period_states'],'method':'Forward dynamic programming over integer clock periods, remaining orders and the two exact vehicle-return times. All admissible simultaneous starts, including waiting, are enumerated at each period.'}
def main():
    p=argparse.ArgumentParser();p.add_argument('--instance',type=Path,required=True);p.add_argument('--output',type=Path,required=True);args=p.parse_args()
    o=solve(json.loads(args.instance.read_bytes()));args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(json.dumps(o,indent=2)+'\n','utf8')
if __name__=='__main__':main()


from api import *

from fractions import Fraction as Q

from decimal import Decimal

import math, json, itertools,collections

from functools import lru_cache

def exact(sense,obj,decision,method,checks):
    obj=Q(obj); v=float(obj)
    decision['objective_value']=v
    checks['exact_value']=str(obj)
    save(sense,v,decision,bound=v,proof=True,method=method,checks=checks)

def p0115():
    # All coefficients stored as terminating base-ten decimals, use an integer lattice at each period.
    import json
    a=json.loads((CASE/'instance.json').read_bytes(),parse_float=Decimal)['model_data']
    actions=a['actions'];n=len(actions)
    def fe(u,b):return sum(a['change_fee'][k]*sum(abs(z-t)for z,t in zip(u[k+'_per_km'],b[k+'_per_km'])) for k in ['price','wage'])
    fees=[[fe(u,b)for b in actions]for u in actions]
    V={'terminal':[0]*n};policy=[];act_set=set();den=1
    for t in sorted({q['time'] for q in a['states'] if q['id']!='terminal'},reverse=True):
        entries=[q['id']for q in a['states']if q['time']==t and q['id']!='terminal']
        probs=[e['probability']for s in entries for b in a['transition_reward'][s]for e in b['next']]
        rewards=[b['reward']for s in entries for b in a['transition_reward'][s]]
        def scale(l):return 10**max(max(0,-Decimal(v).as_tuple().exponent)for v in l)
        base=scale(probs);fg=scale([a['gamma']]);new=math.lcm(den*base*fg,scale(rewards),scale(itertools.chain.from_iterable(fees)))
        mult=int(a['gamma']*fg)*(new//(den*base*fg))
        pen=[[int(Q(v)*new)for v in row]for row in fees] if t else [[0]*n]
        for sid in entries:
            vals=[]
            for j,b in enumerate(a['transition_reward'][sid]):
                assert sum(e['probability']for e in b['next'])==1
                vals.append(int(Q(b['reward'])*new)+mult*sum(int(e['probability']*base)*V[e['state']][j]for e in b['next']))
            V[sid]=[]
            for l,row in enumerate(pen):
                val,i=max((z-k,j) for j,(z,k)in enumerate(zip(vals,row)))
                V[sid].append(val);act_set.add(i);policy.append([sid,l if t else -1,i,val/new])
        den=new
    assert len(policy)==21393
    exact('max',sum(Q(f)*V[s][0]/den for s,f in a['initial_distribution'].items()),{'policy':policy},'Exact integer backward induction over all states and 216 actions',dict(states=len(policy),used_actions=len(act_set)))


if __name__=='__main__':
    p0115()

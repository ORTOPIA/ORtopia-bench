"""Non-anticipative policy verifier for the original continuous time process. No truncation of the fleet state."""
from fractions import Fraction as F
from collections import Counter
import json,hashlib,math,random,statistics,itertools,bisect
def validate(x,d):
    # Priority lists are a compact default rule. Each reachable state may have its own distribution instead.
    assert set(d)<={'priority','policy'} and d
    table=d.get('priority')
    I=x['driver_types'];J=x['rider_types'];M=len(x['period_hours'])
    if table is not None:
        assert len(table)==M
        for block in table:
            assert len(block)==J
            for row in block:
                assert type(row)==list and len(set(row))==len(row) and all(type(i)is int and 1<=i<=I for i in row)
    state={}
    for m,*row in d.get('policy',[]):
        assert len(row)==2*I+2
        q,j,a=tuple(row[:I]),row[I],row[I+1:]
        key=m,q,j
        assert key not in state and type(m)is int and 0<=m<M and type(j)is int and 1<=j<=J
        assert all(type(e)is int and e>=0 for e in q) and sum(q)>0
        assert all(type(e)in (int,float) and math.isfinite(e) and e>=0 for e in a) and abs(math.fsum(a)-1)<=2e-14
        assert all(q[i]>0 or a[i+1]==0 for i in range(I))
        state[key]=list(itertools.accumulate(a))
    if table is None:
        # Explicit finite-state tables only suffice when there is no replenishment.
        assert not any(F(k) for v in x['new_driver_rate_per_hour'] for k in (v if isinstance(v,list)else [v]))
        assert all((m,q,j) in state for q in itertools.product(*(range(s+1)for s in x['initial_idle_by_type'])) if sum(q) for m in range(M)for j in range(1,J+1))
    assert len(x['patience_units'])==4 and x['patience_units']==sorted(set(x['patience_units']))
    for m in range(M):
        for j in range(J):
            p=list(map(F,x['patience_probabilities'][m][j]));assert len(p)==4 and min(p)>=0 and sum(p)==1
    return state,table
def simulate(x,verified,seed):
    rules,table=verified;g=random.Random(seed);stock=list(x['initial_idle_by_type']);h=list(map(lambda v:float(F(v)),x['exit_hazard_per_driver_hour']))
    starts=stock[:];match=[0]*len(stock);exits=[0]*len(stock);score=0
    for m,dur in enumerate(x['period_hours']):
        t=0;end=float(F(dur))
        new=[float(F(v)) for v in x['new_driver_rate_per_hour'][m]];rides=[float(F(v)) for v in x['rider_rate_per_hour'][m]]
        probs=[list(itertools.accumulate(float(F(u))for u in v))for v in x['patience_probabilities'][m]]
        while True:
            I=len(stock);rates=new+[a*b for a,b in zip(h,stock)]+rides;rate=sum(rates)
            if rate==0:break
            t+=g.expovariate(rate)
            if t>=end:break
            k=bisect.bisect_right(list(itertools.accumulate(rates)),g.random()*rate)
            if k<I:stock[k]+=1;starts[k]+=1
            elif k<2*I:
                assert stock[k-I]>0
                stock[k-I]-=1;exits[k-I]+=1
            else:
                j=k-2*I
                if not any(stock):continue
                # No customer patience is revealed before the recommendation.
                rule=rules.get((m,tuple(stock),j+1))
                if rule is not None:a=bisect.bisect_right(rule,g.random())
                else:a=next((i for i in table[m][j]if stock[i-1]),0)
                if not a:continue
                assert 1<=a<=I and stock[a-1]>0
                wait=x['patience_units'][bisect.bisect_right(probs[j],g.random())]
                if wait>=x['pickup_time_units'][a-1][j]:
                    stock[a-1]-=1;match[a-1]+=1;score+=x['match_reward'][a-1][j]
    assert min(stock)>=0 and all(v==a-b-c for v,a,b,c in zip(stock,starts,match,exits))
    return score
def check(pid,instance,solution,scratch):
    try:
        raw=instance.read_bytes();x=json.loads(raw);packet=json.loads(solution.read_bytes())
        assert __debug__ and packet['problem_id']==pid and packet['instance_sha256']==hashlib.sha256(raw).hexdigest()
        assert packet['instance_id']=='P0019-REAL45-R3' and not packet.get('template')
        spec=validate(x,packet['decisions'])
        trials=[simulate(x,spec,i+19000)for i in range(256)]
        return dict(passed=True,category='verified',scope='nonanticipativity by construction, 256 independent sample paths, score in input reward units',paths=len(trials),value=statistics.mean(trials),standard_error=statistics.stdev(trials)/math.sqrt(len(trials)),optimality_checked=False,objective_verified=False)
    except Exception as e:
        return dict(passed=False,reason=str(e) or type(e).__name__)


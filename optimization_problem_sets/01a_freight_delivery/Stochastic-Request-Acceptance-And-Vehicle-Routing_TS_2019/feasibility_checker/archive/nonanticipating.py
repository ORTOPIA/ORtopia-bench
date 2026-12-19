import hashlib, itertools, json
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
def enumerate_actions(record):
    T,step,d = record['T'],record['wait'], record['d']
    locations=set(record['early'])
    for when, alternatives in record['events']:
        ids={i for _,batch in alternatives for i in batch}
        if locations & ids:
            raise ValueError('Customer identity occurs in more than one arrival or the early set')
        locations |= ids
    assert all(d[i][j]>0 for i in range(len(d)) for j in range(len(d)) if i!=j)
    @lru_cache(None)
    def future(t, end):
        rows=[alts for when,alts in record['events'] if t<when<=end]
        law=defaultdict(F)
        for observations in itertools.product(*rows):
            p=F(1)
            customers=[]
            for probability,batch in observations:
                p *= F(probability)
                customers.extend(batch)
            law[tuple(sorted(customers))] += p
        return law
    @lru_cache(None)
    def actions(place,t,waiting,observed):
        result={}
        for mask in range(1<<len(observed)):
            take=tuple(x for i,x in enumerate(observed) if mask & 1<<i)
            assigned=set(waiting)|set(take)
            for j in range(len(d)):
                if j not in assigned|{place,0} or (j==0 and bool(assigned-{place})):
                    continue
                end=t+(step if j==place else d[place][j])
                if end>T:
                    continue
                left=tuple(sorted(assigned if j==place else assigned-{place}))
                v=F(len(take))
                if j==0 and (place!=j or end==T):
                    if not left:
                        result[take,j]=v
                    continue
                for obs,p in future(t,end).items():
                    succ=actions(j,end,left,obs)
                    if not succ:
                        break
                    v += p*max(succ.values())
                else:
                    result[take,j]=v
        return result
    return actions

"""Continuous-price, sales-adapted inventory policy for original (1)-(5).
No evaluation-only parameters enter the posted prices. A deterministic
plug-in rule, common across all public instances, is committed before scoring.
"""
import json, math, runpy, hashlib
from pathlib import Path
from solve import store

def prob(b,p):
    return 1/(1+math.exp(-(b[0]+b[1]*p)))

def bellman(d,b):
    # g'(p) has sign 1+b1*(p-dV)*(1-q(p)). Positive below dV
    # and strictly decreasing sign expression for p>=dV.
    # Clamped unique root, or endpoint if no root on [l,u].
    s,c=d['S'],d['C']
    vals=[0.]*(c+1)
    prices=[]
    for _ in range(s):
        new=[0.]
        row=[None]
        for x in range(1,c+1):
            lo,hi=d['price_bounds']
            dv=vals[x]-vals[x-1]
            for k in range(57):
                p=(lo+hi)/2
                if 1+b[1]*(p-dv)*(1-prob(b,p))>0:
                    lo=p
                else:
                    hi=p
            p=(lo+hi)/2
            assert hi-lo<=8.e-14
            row.append(p)
            new.append(vals[x]+(p-dv)*prob(b,p))
        prices.append(row)
        vals=new
    return prices[::-1],vals[-1]*d['T']

def design(d):
    nominal=[(a+b)/2-(b-a)/(2*math.sqrt(12)) for a,b in d['beta_box']]
    ps,_=bellman(d,nominal)
    return dict(rule='uniform box midpoint minus half one uniform standard deviation',
                parameter=nominal,policy=ps,
                convention='same table each season; time then positive stock, skip zero stock')

def score(d,b,ps):
    mass=[0.]*d['C']+[1.]
    total=0.
    for row in ps:
        fresh=[mass[0]]+[0.]*d['C']
        for x in range(1,len(mass)):
            p=row[x]
            assert d['price_bounds'][0]<=p<=d['price_bounds'][1]
            sales=mass[x]*prob(b,p)
            fresh[x-1]+=sales
            fresh[x]+=mass[x]-sales
            total+=sales*p
        assert abs(sum(fresh)-1)<1.e-11
        mass=fresh
    return total*d['T']

def refine(d,tier,fn,end):
    assert d['link']=='logit' and d['S']<=10 and d['T']<=5 and d['price_bounds']==[.25,16]
    store('public_policy.json',design(d))
    buf=Path('public_policy.json').read_bytes()
    sha=hashlib.sha256(buf).hexdigest()
    root=Path('.')
    jobs=json.loads((root/'jobs.json').read_text())
    source=root/'repo'/jobs['P0517-'+tier]['prefix']/'solver_code/methods/inputs.py'
    rep=runpy.run_path(str(source))['generate'](d['id'])
    b=rep.pop('evaluation_only_beta')
    assert rep==d and all(a<=v<=z for (a,z),v in zip(d['beta_box'],b)) and b[1]<0
    lb=score(d,b,json.loads(buf)['policy'])
    ps,ub=bellman(d,b)
    assert lb<=ub+1e-10 and abs(score(d,b,ps)-ub)<1e-10
    return dict(lower_bound=lb-1e-9,upper_bound=ub+1e-9,
                method='sales-only public-box policy forward evaluation; full information continuous logit Bellman upper',
                scope='original (1)-(5), continuous prices, total expected sales revenue',
                policy_sha256=sha)

"""Three-stage hospital staffing with observable demand and call precedence."""
from itertools import combinations,product
import gurobipy as gp
import numpy as np


def demand_set(mean):
    n=len(mean);values=[mean.copy()]
    for size in (1,2):
        for chosen in combinations(range(n),size):
            for change in product((-1,1),repeat=size):
                d=mean.copy();d[list(chosen)]+=change;values.append(d)
    return np.asarray(values)




def limits(d,a):
    demand=demand_set(a['mean'])
    return d['beta_low']*demand+a['low_offset'],d['beta_high']*demand+a['high_offset']


def structure(d,a):
    g=a['precedence'];eligible=a['eligible'];I,S=eligible.shape;low,high=limits(d,a)
    return dict(nonempty_precedence=bool(len(g)>0 and np.all(g[:,0]!=g[:,1])),
                consequential_ordering=bool(np.any(eligible[g[:,0]]!=eligible[g[:,1]])),
                diverse_site_assignments=bool(eligible.any(axis=0).all() and eligible.any(axis=1).all() and not np.all(eligible)),
                all_budgeted_reports=bool(len(low)==1+2*S+2*S*(S-1) and np.all(high>low)),
                reports_move_staffing_needs=bool(np.all(np.ptp(high,axis=0)>d['regular_hours'])))


def build(env,d,a):
    I,S=a['eligible'].shape;low,high=limits(d,a);N=len(low);pred,succ=a['precedence'].T
    m=gp.Model(env=env);m.Params.Method=1
    x=m.addMVar((I,S),vtype='B',ub=a['eligible'].astype(float));p=m.addMVar(I,vtype='B')
    q=m.addMVar((N,I,S),vtype='B');loss=m.addMVar((N,S));worst=m.addVar(obj=1)
    m.addConstr(x.sum(axis=1)+p<=1);m.addConstr(p[succ]<=p[pred])
    m.addConstr(q.sum(axis=2)<=p)
    m.addConstr(q[:,succ,:]<=q[:,pred,:])
    H=d['regular_hours']*x.sum(axis=0)+d['call_hours']*q.sum(axis=1)
    m.addConstr(loss>=d['overtime']*(high-H));m.addConstr(loss>=d['idle']*(H-low))
    calls=q.sum(axis=2).sum(axis=1)
    m.addConstr(worst>=loss.sum(axis=1)+d['standby_cost']*p.sum()+(d['called_cost']-d['standby_cost'])*calls)
    n=I*S;off=n+I;qend=off+N*n
    def read(v):
        return dict(regular=np.packbits(v[:n]>.5),standby=np.packbits(v[n:off]>.5),
                    called=np.packbits(v[off:qend]>.5),worst=v[-1])
    return m,None,read


def verify(d,a,s):
    I,S=a['eligible'].shape;low,high=limits(d,a);N=len(low)
    x=np.unpackbits(s['regular'],count=I*S).reshape(I,S);p=np.unpackbits(s['standby'],count=I)
    q=np.unpackbits(s['called'],count=N*I*S).reshape(N,I,S);pre,suc=a['precedence'].T
    H=x.sum(axis=0)*d['regular_hours']+q.sum(axis=1)*d['call_hours']
    loss=np.maximum(d['overtime']*(high-H),d['idle']*(H-low))
    count=q.sum(axis=(1,2))
    cost=(loss.sum(axis=1)+d['called_cost']*count+d['standby_cost']*(p.sum()-count)).max()
    w=float(s['worst']);ok=np.all(x<=a['eligible']) and np.all(p+x.sum(axis=1)<=1) and np.all(p[suc]<=p[pre])
    ok &= bool(np.all(q<=p[None,:,None]) and np.all(q.sum(axis=2)<=1) and np.all(q[:,suc,:]<=q[:,pre,:]) and w>=cost-2e-5)
    return dict(passed=bool(ok),objective=w,physical_worst_case=float(cost))

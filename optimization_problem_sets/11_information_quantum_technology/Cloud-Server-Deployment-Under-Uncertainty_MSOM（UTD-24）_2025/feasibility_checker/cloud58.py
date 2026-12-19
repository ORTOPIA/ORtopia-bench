"""P0058 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    early=d['early'];S=d['scenarios'];L=d['centers'];J=d['suppliers'];cap=a['throughput'];G=len(cap);g=a['groups'];x=s['extra'];tol=2e-5
    ok=bool(np.all((x>=0)&(x<=a['expansion'])))
    def replay(p):
        nonlocal ok
        c=a[p+'_center'];v=a[p+'_supplier'];dock=a[p+'_dock'];penalty=a[p+'_penalty'];ship=a[p+'_ship']
        scenarios,n,R=c.shape;T=dock.shape[2]
        z=np.unpackbits(s[p+'_z'],count=c.size*T).reshape(scenarios,n,R,T)
        w=np.unpackbits(s[p+'_w'],count=v.size).reshape(v.shape)
        count=z.sum(axis=(2,3));ok &= bool(np.all(count<=1) and np.array_equal(count,w.sum(axis=2)))
        cc=np.zeros((scenarios,L,T));gg=np.zeros((scenarios,G,T));ss=np.zeros((scenarios,J))
        i,j,r,t=np.nonzero(z);place=c[i,j,r];np.add.at(cc,(i,place,t),1)
        for k in range(g.shape[1]):np.add.at(gg,(i,g[place,k],t),1)
        i,j,r=np.nonzero(w);np.add.at(ss,(i,v[i,j,r]),1)
        cost=((1-count.astype(int))*penalty).sum(axis=1)+(dock*z.sum(axis=2)).sum(axis=(1,2))+(ship*w).sum(axis=(1,2))
        return cc,gg,ss,cost
    cc,gg,ss,first=replay('known');sc,sg,sv,cost=replay('new')
    ok &= bool(np.all(cc[0,:,:early].sum(axis=1)<=a['free']) and np.all(gg[0]<=cap) and np.all(sc.sum(axis=2)+cc[0].sum(axis=1)<=a['free']+x)
               and np.all(sg+gg[0,:,early:]<=cap[:,early:]) and np.all(ss[0]+sv<=a['inventory']))
    eta=float(s['eta']);ex=s['excess'];ok &= np.all(ex>=-tol) and np.all(ex+tol>=cost-eta)
    obj=float(a['build_cost']@x+first[0]+eta+ex.sum()/((1-d['alpha'])*S))
    q=np.quantile(cost,d['alpha'],method='inverted_cdf');physical=float(a['build_cost']@x+first[0]+q+np.maximum(cost-q,0).sum()/((1-d['alpha'])*S))
    return dict(passed=bool(ok),objective=obj,empirical_risk_objective=physical)

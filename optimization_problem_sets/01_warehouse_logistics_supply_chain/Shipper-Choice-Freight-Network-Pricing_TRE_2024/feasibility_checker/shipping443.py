"""P0443 registered large-instance feasibility checks."""

import numpy as np

def indices(d,a):
    S,K,L,N=d['services'],d['classes'],d['stops'],d['ports']
    ports=a['route'];s,k,i,h=np.indices((S,K,L,L-1),dtype='i4').reshape(4,-1)
    j=(i+h+1)%L
    od_full=ports[s,i]*N+ports[s,j]
    od_list=np.flatnonzero(~np.eye(N,dtype=bool).ravel())
    od=np.searchsorted(od_list,od_full).astype('i4')
    sk=s*K+k
    B=int(np.ceil(np.log2(d['operating_time']*a['fleet']/a['cycle']+1)).max())
    return s,k,i,j,h+1,sk,od,od_list,B

def verify(d,a,sol):
    N,K,L=d['ports'],d['classes'],d['stops']
    s,k,i,j,dist,sk,od,markets,_=indices(d,a);H=d['competitors']
    v,f,x,z,mult,rate=[np.asarray(sol[n]) for n in ('ships','frequency','cargo','external','multiplier','price')]
    tol=2e-5
    if any(not np.isfinite(t).all() or t.min()<-tol for t in (v,f,x,z,mult,rate)):return dict(passed=False,objective=0.)
    if any(np.max(np.abs(t-np.rint(t)))>tol for t in (v,f,x)):return dict(passed=False,objective=0.)
    v,f,x=[np.rint(t).astype('i8') for t in (v,f,x)]
    ext=a['outside'].reshape(-1,H)[markets];base=a['operator'].ravel()[markets];demand=a['demand'].ravel()[markets]
    covered=np.bincount(od,weights=f[sk],minlength=len(markets));sold=np.bincount(od,weights=x,minlength=len(markets))
    slack=-base+rate-covered-mult;other_slack=-ext-mult[:,None]
    leg=np.zeros((len(f),L),dtype='i8')
    for step in range(L-1):
        take=dist>step;np.add.at(leg,(sk[take],(i[take]+step)%L),x[take])
    okay=(np.all(v.reshape(-1,K).sum(axis=0)<=a['fleet']) and np.all(f<=d['frequency_cap']) and
          np.all(f*a['cycle'].ravel()<=v*d['operating_time']) and np.all(leg<=f[:,None]*a['capacity'][np.arange(len(f))%K,None]) and
          np.all(np.abs(sold+z.sum(axis=1)-demand)<=tol) and min(slack.min(),other_slack.min())>=-tol and
          max(slack.max(),other_slack.max())<=d['utility_big_m']+tol and
          np.all(slack[sold>0]<=tol) and np.all(other_slack[z>tol]<=tol))
    objective=demand@mult+(z*ext).sum()+x@(base[od]+f[sk]-a['handling'][s,k,i,j])-f@a['fixed'].ravel()
    return dict(passed=bool(okay),objective=float(objective),operator_cargo=int(x.sum()),active_services=int(np.count_nonzero(f)),
                vessel_types_used=int(np.count_nonzero(v.reshape(-1,K).sum(axis=0))))

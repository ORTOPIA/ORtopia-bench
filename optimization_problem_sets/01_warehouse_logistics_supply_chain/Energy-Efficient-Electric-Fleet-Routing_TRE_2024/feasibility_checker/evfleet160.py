"""P0160 registered large-instance feasibility checks."""

import numpy as np

def roads(d,a):
    pts=a['xy'];delta=pts[:,None]-pts[None,:];dist=np.linalg.norm(delta,axis=2)*(1+.035*np.abs(np.sin(.13*(pts[:,0,None]+pts[None,:,1]))))
    terrain=.06*(1+np.sin(.20*pts[:,0,None]-.16*pts[None,:,1]));energy=np.array([dist*(1+terrain),dist*(1.11+terrain+.03*np.cos(.1*delta[:,:,0]))]);time=np.array([np.maximum(5,np.ceil(dist)),np.maximum(5,np.ceil(1.17*dist+1))]);time[:,0,-1]=0
    return time,energy,dist

def verify(d,a,s):
    n=d['customers'];k=d['vehicles'];copies=min(n,int(a['payload'].max()//a['demand'][1:n+1].min()))+1;phys=np.r_[0,np.arange(1,n+1),np.full(copies,n+1),n+2];nn=len(phys);end=nn-1;active=np.flatnonzero(a['charge_power'][phys]>0);tt,ee,dd=roads(d,a);bad=dict(passed=False,objective=0.);tol=2e-5
    v,i,j,p=(np.asarray(s[key]) for key in ('vehicle','source','dest','phase'))
    if any(z.ndim!=1 or z.dtype.kind not in 'iu' for z in (v,i,j,p)) or not len(v)==len(i)==len(j)==len(p):return bad
    if any(np.any((z<0)|(z>=cap)) for z,cap in ((v,k),(i,end),(j,nn),(p,2))) or np.any(j==0):return bad
    setup=np.zeros((k,nn));C=np.asarray(s['setup']);Q=np.asarray(s['charge']);T=np.asarray(s['time']);B=np.asarray(s['battery']);loss=np.asarray(s['loss'])
    if any(data.shape!=shape or not np.isfinite(data).all() for data,shape in ((T,(k,nn)),(B,(k,nn)),(C,(k,len(active))),(Q,(k,len(active)-1)),(loss,(k,end)))):return bad
    setup[:,active]=C;charge=np.zeros_like(setup);charge[:,active[1:]]=Q
    if np.any((C!=0)&(C!=1)) or np.any(Q< -tol) or np.any(loss< -tol):return bad
    used=[];objective=0.;distance=0.;positive_charges=0
    for vehicle in range(k):
        ids=np.flatnonzero(v==vehicle);following={i[e]:e for e in ids};node=0;seen=set();load=0.;route_E=0.;travel_time=0.;soc=a['battery'][vehicle];tm=a['start'][vehicle]
        if len(following)!=len(ids):return bad
        while node!=end:
            if node in seen or node not in following:return bad
            seen.add(node);e=following[node];dest=j[e];fr,to=phys[node],phys[dest];period=int(tm>=d['shift']);refill=charge[vehicle,node];on=setup[vehicle,node]
            if p[e]!=period or abs(T[vehicle,node]-tm)>tol or abs(B[vehicle,node]-soc)>tol:return bad
            if fr==to and not (node==0 and dest==end):return bad
            if soc<a['reserve'][vehicle]-tol or refill>0 and not on and refill>tol or refill+soc>a['battery'][vehicle]+tol:return bad
            gain_time=refill/min(a['charge_power'][fr],a['power'][vehicle]) if a['charge_power'][fr]>0 else 0.
            if node==0 and dest==end and (on or loss[vehicle,node]>tol):return bad
            predicted=ee[period,fr,to]*a['efficiency'][vehicle];route_E+=predicted;energy=predicted+loss[vehicle,node];objective+=energy;positive_charges+=refill>tol
            travel_time+=tt[period,fr,to]+a['service_time'][fr];tm+=tt[period,fr,to]+a['service_time'][fr]+gain_time+on*d['setup'];soc+=refill-energy;distance+=dd[fr,to]
            if 1<=node<=n:used.append(node);load+=a['demand'][fr]
            node=dest
        if len(seen)!=len(ids) or any((setup[vehicle,q]>.5 or charge[vehicle,q]>tol or loss[vehicle,q]>tol) for q in range(end) if q not in seen):return bad
        if load>a['payload'][vehicle] or abs(T[vehicle,end]-tm)>tol or abs(B[vehicle,end]-soc)>tol or tm>a['deadline'][vehicle]+tol or soc<a['reserve'][vehicle]-tol or soc>a['battery'][vehicle]+tol:return bad
        if charge[vehicle].sum()>route_E+tol or a['battery'][vehicle]-soc>min(d['depot_rate'],a['power'][vehicle])*(a['post_deadline'][vehicle]-tm)+tol:return bad
    return dict(passed=sorted(used)==list(range(1,n+1)),objective=float(objective),driven_distance=float(distance),positive_charge_stops=int(positive_charges))

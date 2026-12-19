"""P0055 registered large-instance feasibility checks."""

import numpy as np

def network(d,a):
    n=d["requests"];N=len(a["coords"]);end=N-1
    P=np.arange(1,n+1);D=P+n;C=np.arange(2*n+1,end)
    arcs=~np.eye(N,dtype=bool);arcs[:,0]=False;arcs[end]=False
    # A positive pickup load cannot be followed by an empty charger or end depot.
    # A negative dropoff load cannot immediately follow an empty left depot or
    # empty charger. Summing Eq.15 with the mandatory visits forces x[p,d(p)]=0.
    arcs[np.ix_(P,np.r_[C,end])]=False
    arcs[np.ix_(np.r_[0,C],D)]=False
    arcs[P,D]=False
    arcs[np.ix_(C,C)]&=a["site"][:,None]!=a["site"]
    i,j=np.nonzero(arcs)
    dist=np.linalg.norm(a["coords"][:,None,:]-a["coords"][None,:,:],axis=2)
    return P,D,C,i,j,dist

def verify(d,a,sol):
    P,D,C,i,j,dist=network(d,a);N=len(dist);k=d["vehicles"];n=len(P);m=d["time_bands"]
    names=("x","T","L","B","R","SF","meter_band","meter_value")
    shapes=((k,len(i)),(k,N),(k,N),(k,N),(n,),(2,k,len(C)),(2,k,len(C),m),(2,k,len(C),m))
    # Promote compact numeric decisions before subtracting binary masks
    # or multiplying by a large time bound (e.g. int8 cannot hold 5200).
    if any(np.asarray(sol[key]).dtype.kind not in "biuf" for key in names):
        return dict(passed=False,objective=0.)
    v=[np.asarray(sol[name],dtype=np.float64) for name in names]
    if any(arr.shape!=sh or not np.isfinite(arr).all() for arr,sh in zip(v,shapes)):
        return dict(passed=False,objective=0.)
    x,t,l,b,r,sf,sel,pay=v;B=d["big_m"];err=0.
    def le(lhs,rhs=0):
        nonlocal err
        err=max(err,float(np.max(np.asarray(lhs)-rhs,initial=0)))
    def eq(lhs,rhs=0):le(abs(np.asarray(lhs)-rhs))
    for arr in v:le(-arr)
    for arr in (x,sel):le(arr,1);eq(arr,np.rint(arr))
    road=np.zeros((k,N,N));road[:,i,j]=x
    incoming=road.sum(axis=1);out=road.sum(axis=2)
    eq(incoming[:,1:-1],out[:,1:-1]);eq(incoming[:,P].sum(axis=0),1);eq(incoming[:,D].sum(axis=0),1)
    le(incoming[:,C],1);eq(incoming[:,-1],out[:,0]);le(out[:,0],1);eq(out[:,P],incoming[:,D])
    le(a["lo"],t);le(t,a["hi"]);le(l,d["capacity"]);eq(l[:,np.r_[0,C,N-1]],0)
    le(t[:,P]+a["service"][P]+dist[P,D]*d["time_per_km"],t[:,D])
    le(t[:,D]-t[:,P]+a["service"][D]-a["service"][P],a["rho"])
    le(t[:,D]-t[:,P]-a["service"][P]-dist[P,D]*d["time_per_km"],r)
    eq(b[:,0],d["initial"]);le(d["reserve"],b[:,-1])
    le(t[:,C]+a["service"][C],sf[0]);le(sf[0],sf[1])
    recharge=(sf[1]-sf[0])*d["charge_rate"];le(b[:,C]+recharge,d["battery"])
    dep_b=b.copy();dep_b[:,C]+=recharge
    dep_t=t+a["service"];dep_t[:,C]=sf[1]
    # All forbidden arcs have zero physical decision, and the horizon and
    # battery bounds imply their original inactive big-M equations.
    le(dep_t[:,i]+dist[i,j]*d["time_per_km"]-t[:,j],B*(1-x))
    le(abs(l[:,i]+a["load"][i]-l[:,j]),B*(1-x))
    le(abs(dep_b[:,i]-dist[i,j]*d["kwh_per_km"]-b[:,j]),B*(1-x))
    eq(sel.sum(axis=-1),incoming[:,C]);knots=a["knots"];rates=a["rates"]
    values=np.r_[0,np.cumsum(np.diff(knots)*rates)];offsets=values[:-1]-knots[:-1]*rates
    le(knots[:-1]-B*(1-sel),sf[:,:,:,None]);le(sf[:,:,:,None],knots[1:]+B*(1-sel))
    le(abs(pay-sf[:,:,:,None]*rates-offsets),B*(1-sel));le(pay,B*sel);le(pay,values[1:])
    meter=(pay[1]-pay[0]).sum(axis=-1);le(-meter)
    obj=float(meter.sum()+d["km_cost"]*np.sum(dist[i,j]*x)+d["excess_cost"]*r.sum())
    return dict(passed=bool(err<=2.e-5),objective=obj,maximum_violation=err,
                meter_cost=float(meter.sum()),total_charge=float(recharge.sum()),vehicles_used=int(np.rint(out[:,0].sum())))

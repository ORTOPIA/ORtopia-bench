"""P0495 registered large-instance feasibility checks."""

from math import ceil
import numpy as np

def dispatch(d,a):
    """Insert the triggering request into actual candidate vehicle tours (P1)."""
    xy=a['xy'];old=a['booked'];C=d['car_seats'];g=d['gamma'];b=d['lookahead']
    def distance(i,j):return float(abs(xy[i]-xy[j]).sum())
    def assess(start,route,release):
        elapsed=0.;passenger_time=0.;onboard={0} if any(rider==0 for _,rider,_ in route) else set();finish={}
        for site,rider,pickup in route:
            elapsed+=distance(start,site);start=site
            if pickup:
                elapsed=max(elapsed,release.get(rider,0.));onboard.add(rider)
                if len(onboard)>C:return None
            else:
                if rider not in onboard:return None
                onboard.remove(rider);passenger_time+=elapsed;finish[rider]=elapsed
        return g*elapsed+(1-g)*(b*elapsed**2+passenger_time),finish
    def offer(origin,dest,earliest):
        pool=[]
        for j,(start,drop,extra,end) in enumerate(old):
            pool.append((distance(start,origin),j,int(start),[(int(drop),0,0),(int(extra),1,1),(int(end),1,0)]))
        for site in np.flatnonzero(a['idle_before']):pool.append((distance(site,origin),len(old)+int(site),int(site),[]))
        winner=None
        for _,j,start,route in sorted(pool)[:d['nearby']]:
            baseline=assess(start,route,{})[0];rider=2
            for k in range(len(route)+1):
                with_pick=route[:k]+[(origin,rider,1)]+route[k:]
                for l in range(k+1,len(with_pick)+1):
                    trial=with_pick[:l]+[(dest,rider,0)]+with_pick[l:]
                    res=assess(start,trial,{rider:earliest})
                    if res is None:continue
                    cand=(res[0]-baseline,j,res[1][rider],k,l)
                    if winner is None or cand<winner:winner=cand
        return winner
    origin,end=map(int,a['request']);stations=a['stations'];k=d['near_stations'];head=d['headway'];options=[]
    direct=offer(origin,end,0.);options.append((direct[0],'r',direct[1],-1,-1,0.))
    entries=sorted(stations,key=lambda i:distance(origin,i))[:k];exits=sorted(stations,key=lambda i:distance(i,end))[:k]
    for s1 in entries:
        for s2 in exits:
            if s1==s2:continue
            ix=int(np.flatnonzero(stations==s1)[0]);jx=int(np.flatnonzero(stations==s2)[0]);line=a['train_time'];leg=abs(line[ix]-line[jx]);transit=head/2+leg
            phase=(line[ix] if ix<jx else line[-1]-line[ix])%head
            def arrival(time):return phase+head*ceil((time-phase)/head)+leg
            first=offer(origin,int(s1),0.);walk_one=3.5*distance(origin,s1);walk_two=3.5*distance(s2,end)
            second=offer(int(s2),end,0.);via_walk=offer(int(s2),end,arrival(walk_one))
            options.append((first[0]+transit+walk_two,'rtw',first[1],int(s1),int(s2),arrival(first[2])))
            options.append((walk_one+transit+via_walk[0],'wtr',via_walk[1],int(s1),int(s2),arrival(walk_one)))
            options.append((first[0]+transit+second[0],'rtr',first[1],int(s1),int(s2),arrival(first[2])))
    return min(options),options

def epoch(d,a):
    chosen,options=dispatch(d,a);_,mode,car,_,exit_zone,arrival=chosen
    idle=a['idle_before'].copy()
    if car>=len(a['booked']):idle[car-len(a['booked'])]-=1
    future=np.zeros(len(idle))
    if mode=='rtr' and arrival<=d['period']:future[exit_zone]+=1
    lam=((a['street_arrivals']+a['train_exit_arrivals']).mean(axis=0)+future)/d['period'];mu=(a['completed_rides']/a['ride_minutes']).mean(axis=0)
    return lam,mu,idle,chosen,options

def travel(a):
    xy=a['xy'];dx=np.abs(xy[:,0,None]-xy[:,0]);dy=np.abs(xy[:,1,None]-xy[:,1]);base=dx+dy
    time=base*(1/a['speed'][:,None]+1/a['speed'])/2
    fee=(.8*dx+1.3*dy)*(a['relocation_tariff'][:,None]+a['relocation_tariff'])/2
    return time,fee

def verify(d,a,sol):
    a=dict(a)
    n=len(a['space']);target=sol['assignment'];src=sol['from_zone'];dst=sol['to_zone'];cars=sol['cars'];ys=sol['servers']
    if (not np.isin(ys,[0,1]).all() or target.shape!=(n,) or src.ndim!=1 or cars.shape!=src.shape or dst.shape!=src.shape or ys.shape!=(int(a['space'].sum()),)
        or sol['dispatched'].shape!=(n,) or sol['received'].shape!=(n,) or any(i.dtype.kind not in 'iu' for i in (src,dst,cars,target))
        or any(np.any((i<0)|(i>=n)) for i in (src,dst,target)) or np.any(cars<=0) or np.any(src==dst)
        or len({(i,j) for i,j in zip(src,dst)})!=len(cars)):return dict(passed=False,objective=0.)
    rate,mu,idle,choice,_=epoch(d,a);t,r=travel(a);violation=[];off=0;ind=np.arange(n);out=np.bincount(src,weights=cars,minlength=n);inc=np.bincount(dst,weights=cars,minlength=n)
    lhs=np.bincount(target,weights=rate,minlength=n);used=set(target.tolist());positions=[]
    for j,count in enumerate(a['space']):
        z=ys[off:off+count];off+=count;positions.append(z.sum())
        violation.extend([np.max(-z),np.max(z-1),np.max(np.diff(z)),lhs[j]-mu[j]*(np.diff(np.r_[0.,a['rho'][:count]])@z)])
        if j in used:violation.append(1-z[0])
    pos=np.array(positions);violation.extend([abs(pos.sum()-idle.sum()),np.max(np.abs(out-sol['dispatched'])),np.max(np.abs(inc-sol['received'])),np.max(out-idle),np.max(pos+out-inc-idle)])
    value=float(rate@t[ind,target]+d['theta']*(cars@r[src,dst]));error=max(0.,*violation)
    return dict(passed=bool(np.isfinite(value) and np.isfinite(violation).all() and error<1e-5 and len(ys)==off),objective=value,
                total_relocated=int(cars.sum()),offsite_zones=int((target!=ind).sum()),maximum_violation=float(error),triggering_mode=choice[1])

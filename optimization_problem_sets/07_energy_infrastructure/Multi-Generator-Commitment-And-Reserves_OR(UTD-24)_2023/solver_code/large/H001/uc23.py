"""P0069. Lagrangian unit pricing with exact piecewise-linear interval DP.

Relax only the 24 load and 24 reserve rows with nonnegative prices. For
each unit, reserve can always be set to installed online capacity. Start
and stop flags cannot both be 1: if x_t=1 then a complete down window
containing t would require a later shutdown (two stops), or x=0 at its
end; the x_t=0 case is symmetric. This argument also enforces minimum
durations up to the horizon, with no inherited duration constraint.
Since all start charges increase, only the immediately preceding in-horizon
run of zeros determines the required charge (time 0 is free).

For a fixed on interval the minimum prefix cost F conditioned on current
power is convex piecewise linear. To extend it to q, minimize F(p) over
q-ru <= p <= q+rd. This shifts negative-slope segments to the left by rd
and positive segments to the right by ru, filling the gap with slope 0,
then clips to [minimum,capacity]. Add the new power price. At a shutdown
also clip q at stop_ramp. A shortest-path DP over these intervals prices
each unit exactly. Store all minimizing powers for backwards recovery.
"""
import time
import numpy as np
from scipy.optimize import minimize
from numba import njit


@njit
def _price(z,cap,lo,initial,p0,up,down,ru,rd,start,stop,fixed,fuel,charge):
    N=cap.size
    T=z.size//2
    power=np.zeros((N,T),z.dtype)
    x=np.zeros((N,T),np.int8)
    costs=np.zeros(N,z.dtype)
    ends=np.empty(T,z.dtype)
    begin=np.empty(T,np.int64)
    pred=np.empty(T,np.int64)
    arg=np.empty((T,T),z.dtype)
    # At most one extra segment per time.
    ll=np.empty((T,T+1),z.dtype)
    rr=np.empty((T,T+1),z.dtype)
    sl=np.empty((T,T+1),z.dtype)
    for i in range(N):
        C=cap[i]
        L=lo[i]
        u=ru[i]
        v=rd[i]
        init=initial[i]!=0
        offok=not init or p0[i]<=stop[i]
        best=0 if offok else 4611686018427387904
        last=-1
        for t in range(T):
            ends[t]=4611686018427387904
        for b in range(T):
            # Cheapest complete prefix waiting to start at b (includes charge).
            if b==0:
                pref=0
            elif offok and (not init or b>=down[i]):
                pref=charge[i,b-1]
            else:
                pref=4611686018427387904
            source=-1
            for e in range(b-down[i]):
                val=ends[e]+charge[i,b-e-2]
                if val<pref:
                    pref=val
                    source=e
            if pref>=4611686018427387904:
                continue
            pred[b]=source
            carry=b==0 and init
            lower=max(L,p0[i]-v) if carry else L
            upper=min(C,p0[i]+u) if carry else min(C,start[i])
            if lower>=upper:
                raise ValueError('degenerate on domain')
            ll[b,0]=lower
            rr[b,0]=upper
            sl[b,0]=fuel[i]-z[b]
            cnt=1
            val=pref+sl[b,0]*lower
            for e in range(b,T):
                val+=fixed[i]-z[T+e]*C
                # val is F(lower) plus previous intervals, including charges.
                low_next=max(L,lower-v)
                argmin=lower
                argval=val
                clipped=val
                vnext=val
                h=0
                for k in range(cnt):
                    left=ll[e,k]
                    right=rr[e,k]
                    slope=sl[e,k]
                    if slope<0:
                        argmin=right
                        argval+=(right-left)*slope
                        clipped+=max(0,min(stop[i],right)-left)*slope
                        vnext+=max(0,min(low_next+v,right)-left)*slope
                        if e+1<T and right-v>low_next:
                            ll[e+1,h]=max(low_next,left-v)
                            rr[e+1,h]=right-v
                            sl[e+1,h]=slope+fuel[i]-z[e+1]
                            h+=1
                arg[b,e]=argmin
                if e==T-1:
                    if argval<best:
                        best=argval
                        last=e
                        begin[e]=b
                    break
                if (carry or e-b+1>=up[i]) and lower<=stop[i] and clipped<ends[e]:
                    ends[e]=clipped
                    begin[e]=b
                    if clipped<best:
                        # Finishing the horizon offline is always allowed.
                        best=clipped
                        last=e
                high_next=min(C,upper+u)
                price=fuel[i]-z[e+1]
                ll[e+1,h]=max(low_next,argmin-v)
                rr[e+1,h]=min(high_next,argmin+u)
                sl[e+1,h]=price
                h+=1
                for k in range(cnt):
                    if sl[e,k]>=0 and ll[e,k]+u<high_next:
                        ll[e+1,h]=ll[e,k]+u
                        rr[e+1,h]=min(high_next,rr[e,k]+u)
                        sl[e+1,h]=sl[e,k]+price
                        h+=1
                lower=low_next
                upper=high_next
                val=vnext+price*lower
                cnt=h
        if best>=4611686018427387904:
            raise ValueError('no unit path')
        costs[i]=best
        while last>=0:
            b=begin[last]
            p=arg[b,last]
            if last<T-1:
                p=min(stop[i],p)
            for t in range(last,b-1,-1):
                if t<last:
                    p=min(p+v,max(p-u,arg[b,t]))
                power[i,t]=p
                x[i,t]=1
            last=pred[b]
    return costs,power,x


def _args(a):
    return tuple(np.ascontiguousarray(a[k]) for k in (
        'capacity','minimum','initial','initial_power','up','down','ramp_up',
        'ramp_down','start_ramp','stop_ramp','fixed','fuel','start_cost'))


def _plan(a,p,x):
    x=x.astype(np.int8)
    prev=np.c_[a['initial'],x[:,:-1]]
    q=np.zeros_like(p)
    gap=np.zeros(x.shape[0],dtype=int)
    for t in range(x.shape[1]):
        active=x[:,t]!=0
        k=np.where(active & (gap>0))[0]
        q[k,t]=a['start_cost'][k,gap[k]-1]
        gap[active]=0
        gap[~active]+=1
    return dict(on=x.astype(bool),start=x>prev,stop=x<prev,start_charge=q,
                power=p,headroom=x*a['capacity'][:,None])


def _init(a):
    score=a['fuel']+a['fixed']/a['capacity']
    o=np.argsort(score)
    guess=score[o][a['capacity'][o].cumsum().searchsorted(a['demand'])]
    return np.r_[guess,np.full(guess.size,0.15)]



# Powers and prices use binary scales so that floor/ceil acts on represented
# data exactly. The only rounding is outwards, with p0 rounded down and
# ramp_up increased by one power tick to compensate at t=0. The relaxed
# minimum-output, looser cap and ramps, and lower charges are valid for every
# schedule of the original unit. The piecewise linear recurrence is continuous
# in power even here: the integer breakpoints are exact, not a grid restriction.
PS,FS=1<<20,1<<22
def _cert(a,prices):
    assert np.all(np.isfinite(prices))
    z=np.rint(prices*FS).astype(np.int64)
    assert (z>=0).all() and z.max()<=50*FS
    assert len(a['demand'])==24 and np.all(a['capacity']<=200)
    assert np.all((a['fuel']>=0)&(a['fuel']<=50))
    assert np.all((a['fixed']>=0)&(a['fixed']<=100))
    assert np.all((a['start_cost']>=0)&(a['start_cost']<=600))
    assert np.all(np.diff(a['start_cost'],axis=1)>=0)
    for k in ('ramp_up','ramp_down','start_ramp','stop_ramp','initial_power','minimum'):
        assert np.all((a[k]>=0)&(a[k]<=200))
    # Per-unit absolute cost <= 24*(200*(50+50)+100+600)*2^42
    # < 2^61. The sentinel 2^62 cannot overflow with a startup charge.
    b=dict(a)
    for k in ('start_ramp','stop_ramp','ramp_down','ramp_up','capacity'):
        b[k]=np.ceil(a[k]*PS).astype(np.int64)
    b['ramp_up']+=1
    for k in ('minimum','initial_power','fuel','fixed','start_cost'):
        scale=PS if k in ('minimum','initial_power') else FS if k=='fuel' else PS*FS
        b[k]=np.floor(a[k]*scale).astype(np.int64)
    cc,pp,xx=_price(z,*_args(b))
    assert cc.dtype==np.int64
    # Check exact agreement of the endpoint recovery and the cost DP.
    q=_plan(b,pp,xx)
    costs=(b['fixed'][:,None]*xx+(b['fuel'][:,None]-z[:24])*pp+
           q['start_charge']-q['headroom']*z[24:]).sum(axis=1)
    assert np.array_equal(costs,cc)
    dem=np.floor(a['demand']*PS).astype(np.int64)
    res=np.floor(a['reserve']*PS).astype(np.int64)
    rhs=np.r_[dem,dem+res]
    total=sum(map(int,cc))+sum(int(i)*int(j) for i,j in zip(rhs,z))
    value=np.nextafter(total/(PS*FS),-np.inf)
    return float(value),dict(prices=z.tolist(),numerator=str(total),denominator=PS*FS,
                             power_scale=PS,price_scale=FS)


def _master(a,state,columns,seconds):
    """Recover a primal by a restricted set partitioning master.

    Continuous mixes of trajectories with the SAME commitment are feasible
    because all power constraints for that commitment are linear. Choose the
    commitment by one binary decision per distinct pattern. Never use the
    restricted objective or its dual bound as a global lower bound.
    """
    from scipy.sparse import coo_matrix
    from scipy.optimize import milp,LinearConstraint,Bounds
    p,x=state
    idx=sorted(columns)
    if not idx:
        return None
    loc=np.array(idx)
    rhs=np.r_[a['demand']-p.sum(axis=0)+p[loc].sum(axis=0),
              a['demand']+a['reserve']-a['capacity']@x+a['capacity'][loc]@x[loc]]+1.e-6
    rows=[]; cols=[]; vals=[]; obj=[]; intg=[]; chosen=[]
    lower=list(rhs)+[1.]*len(idx)
    upper=[np.inf]*48+[1.]*len(idx)
    for pos,i in enumerate(idx):
        patterns=columns[i]
        for key,choices in patterns.items():
            xb=np.frombuffer(key,dtype=np.int8)
            usebin=len(patterns)>1
            if usebin:
                t=len(obj)
                rows.extend((48+pos,len(lower)))
                cols.extend((t,t));vals.extend((1.,-1.))
                row=len(lower)
                lower.append(0.)
                upper.append(0.)
                obj.append(0.)
                intg.append(1)
            else:
                row=48+pos
            gap=0
            charge=0.
            for bit in xb:
                if bit:
                    if gap>0:
                        charge+=a['start_cost'][i,gap-1]
                    gap=0
                else:
                    gap+=1
            for power in choices.values():
                rhscol=np.r_[power,a['capacity'][i]*xb]
                ii=np.flatnonzero(rhscol)
                t=len(obj)
                rows.extend(ii)
                cols.extend([t]*len(ii))
                vals.extend(rhscol[ii])
                rows.append(row);cols.append(t);vals.append(1.)
                obj.append(charge+a['fuel'][i]*power.sum()+a['fixed'][i]*xb.sum())
                intg.append(0)
                chosen.append((t,i,xb,power))
    mat=coo_matrix((vals,(rows,cols)),shape=(len(lower),len(obj))).tocsc()
    opt=dict(time_limit=seconds,mip_rel_gap=0.,presolve=True)
    r=milp(obj,integrality=intg,bounds=Bounds(0.,1.),
           constraints=LinearConstraint(mat,lower,upper),options=opt)
    if r.x is None:
        return None
    xp=x.copy()
    pp=p.copy()
    pp[loc]=0
    for t,i,xb,power in chosen:
        if r.x[t]>1.e-10:
            xp[i]=xb
            pp[i]+=r.x[t]*power
    return _plan(a,pp,xp)


def _primal(a,z,state,deadline):
    p,x=state
    args=_args(a)
    columns={}
    def insert(i,power,pattern):
        columns.setdefault(i,{}).setdefault(pattern.tobytes(),{})[
            power.round(7).tobytes()]=power.copy()
    rng=np.random.default_rng(69)
    for ss in [0.0001]*20+[0.001]*20+[0.004]*16+[0.012]*10+[0.024]*8:
        if time.time()>deadline-12:
            break
        zz=np.maximum(0.,z+rng.normal(0.,ss,z.shape)*(z>0.))
        _,pp,xx=_price(zz,*args)
        for i in np.where(np.max(np.abs(pp-p),axis=1)>1.e-7)[0]:
            if i not in columns:
                insert(i,p[i],x[i])
            insert(i,pp[i],xx[i])
    return _master(a,state,columns,max(.2,min(18.,deadline-time.time()-4)))


def solve(n,d,a,out,deadline):
    assert n=='P0069-large'
    args=_args(a)
    rhs=np.r_[a['demand'],a['demand']+a['reserve']]
    best=-np.inf
    seen=0
    def fun(z):
        nonlocal best,seen
        if seen and time.time()>deadline-8:
            raise TimeoutError
        c,p,x=_price(z,*args)
        val=c.sum()+rhs@z
        if val>best:
            best=val
            state.update(z=z.copy(),p=p,x=x)
        seen+=1
        return -val,np.r_[p.sum(axis=0),a['capacity']@x]-rhs
    state={}
    try:
        minimize(fun,_init(a),jac=True,method='L-BFGS-B',bounds=[(0.,50.)]*48,
                 options={'maxiter':180,'ftol':1.e-13,'maxcor':30})
    except TimeoutError:
        pass
    z=state['z']
    bound,certificate=_cert(a,z)
    result=dict(bound=bound,method='unit interval pricing and integer dual certificate',
                evaluations=seen,certificate=certificate)
    if time.time()<deadline-12:
        plan=_primal(a,z,(state['p'],state['x']),deadline)
        if plan is not None:
            result['solution']=plan
    return result

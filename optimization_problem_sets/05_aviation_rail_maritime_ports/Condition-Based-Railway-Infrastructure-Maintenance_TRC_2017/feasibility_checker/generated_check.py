"""Feasibility checks for freshly generated instances."""

import math, hashlib, io
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


def load_private(d, instance, scratch):
    if not d.get("oracle_sha256"):
        return None
    candidates = (scratch / "design-oracle.npz", instance.with_name("design-oracle.npz"))
    for path in candidates:
        if path.is_file() and not path.is_symlink():
            if path.stat().st_size > 512 * 1024**2:
                continue
            raw = path.read_bytes()
            if hashlib.sha256(raw).hexdigest() == d["oracle_sha256"]:
                with np.load(io.BytesIO(raw), allow_pickle=False) as f:
                    return dict(f)
    return None


from fractions import Fraction


def cluster_segments(d,weights,duration):
    # Use q=(on-off)*total_length + off*(U-first). The end-coordinate
    # and q suffice to extend any partial chain. Combining the old
    # first-position loops preserves the order of tied choices.
    U=d['upper_km']
    K=d['max_clusters']
    minimum=d['cluster_length_min']
    maximum=d['cluster_length_max']
    on=d['physical_time_per_km_on']
    off=d['physical_time_per_km_off']
    switch=d['cluster_switch']
    base=U+1
    limit=on*U
    neg=-10**14
    vals=np.full((U+1,limit+1),neg,dtype=np.int64)
    codes=np.zeros_like(vals)
    prefix=np.r_[0,weights.cumsum()]
    left,end=np.nonzero((np.arange(base)[None,:]-np.arange(base)[:,None]>=minimum)&
                        (np.arange(base)[None,:]-np.arange(base)[:,None]<=maximum))
    col=(on-off)*(end-left)+off*(U-left)
    vals[end,col]=(prefix[end+1]-prefix[left])*base+U-left
    codes[end,col]=left*base+end
    last=np.arange(base)[:,None]
    best=K*base+U
    used=code=0
    for m in range(1,K+1):
        extension=last if m==K else np.maximum(U,last+1)
        time=d['slot_setup']+m*switch+np.arange(limit+1)+off*(extension-U)
        # Inactive intervals start strictly beyond the physical line.
        closed=(last==U)|(m==K)
        bound=np.where(closed,duration.numerator//duration.denominator,
                       (duration.numerator-1)//duration.denominator)
        scores=np.where(time<=bound,vals+(K-m)*base,neg)
        j=int(np.argmax(scores))
        if scores.flat[j]>best:
            best=int(scores.flat[j])
            used=m
            code=int(codes.flat[j])
        if m==K:break
        prev=np.maximum.accumulate(vals,axis=0)
        which=np.maximum.accumulate(np.where(prev==vals,last,0),axis=0)
        saved=np.take_along_axis(codes,which,axis=0)
        new=np.full_like(vals,neg)
        choice=np.zeros_like(vals)
        for width in range(minimum,maximum+1):
            start=np.arange(1,U-width+1)
            stop=start+width
            offset=(on-off)*width
            proposal=prev[start-1,:-offset]+base*(prefix[stop+1]-prefix[start])[:,None]
            better=proposal>new[stop,offset:]
            new[stop,offset:]=np.where(better,proposal,new[stop,offset:])
            choice[stop,offset:]=np.where(better,saved[start-1,:-offset]*base**2+
                                           (start*base+stop)[:,None],choice[stop,offset:])
        vals,codes=new,choice
    segments=[]
    for _ in range(used):
        code,right=divmod(code,base)
        code,left=divmod(code,base)
        segments.append((left,right))
    return segments[::-1]


def treatment(d,a,state,plan):
    from railmaint478 import possessions
    selected=np.flatnonzero(plan[:,0])
    treated=np.zeros_like(state,dtype=bool)
    if not len(selected):return treated
    sites=a['physical_positions'][selected].ravel()
    severity=state[selected].ravel()
    U=d['upper_km']
    # The published estimation rule gives 1.45 times the span plus a
    # small positive term. Use 1/100 time unit, recorded in the result.
    estimate=Fraction(145*int(np.ptp(sites))+1,100)
    fee=Fraction(str(d['feedback_mu']))
    while True:
        require(estimate+d['slot_setup']<=d['slot_breaks'][-1],"No available possession interval")
        _,slots=possessions(d,estimate)
        remaining=np.ones(len(sites),dtype=bool)
        for start,end in slots:
            # One unused cluster is worth 1/8, so scale integer weights
            # by eight in the original exact interval dynamic program.
            weights=np.bincount(sites[remaining],weights=8*severity[remaining],minlength=U+1).astype(int)
            segments=cluster_segments(d,weights,Fraction(end-start))
            for low,high in segments:
                remaining&=(sites<low)|(sites>high)
        unserved=Fraction(int(severity[remaining].sum()),int(severity.sum()))
        extension=Fraction(int(remaining.sum())*U*d['physical_time_per_km_on'],len(sites))
        if not remaining.any() or unserved<=fee*extension:
            treated[selected]=(~remaining).reshape(len(selected),-1)
            return treated
        estimate+=extension


def verify(d,a,s,instance,scratch):
    a=dict(a)
    n,S,P=a['increments'].shape
    H=d['control']
    T=d['rolling_steps']
    z=s['renewal']
    require(set(s)=={'renewal'} and z.shape in ((n,H),(T,n,H)) and ((z==0)|(z==1)).all(), 'Expected one binary calendar per rolling step')
    z=z.astype(np.int64).reshape((-1,n,H))
    # The submitted plans are fixed in advance. The checker alone uses
    # later observations, so no future sample enters a submitted decision.
    hidden=load_private(d,instance,scratch)
    state=a['unit_severity'].astype(np.int64)
    units=state.shape[1]
    require(units==d['physical_units_per_component'],'Wrong physical unit dimension')
    for step,plan in enumerate(z):
        shift=(step+np.arange(H))%H
        require((a['labor']@plan<=a['working_time'][shift]).all() and (a['parts']@plan<=a['parts_budget'][shift]).all(), 'Budget exceeded')
        require((plan.sum(axis=1)<=d['max_renewals']).all(),'Too many renewals')
        history=np.column_stack((z[:step,:,0].T,plan))
        require(np.all(np.lib.stride_tricks.sliding_window_view(history,d['spacing'],axis=1).sum(axis=2)<=1),'Renewal spacing')
    costs=[]
    for step,plan in enumerate(z):
        if step==0:
            inc,renewed=a['increments'],a['renewed']
        else:
            inc=np.concatenate((a['increments'][:,:,step:],hidden['future_increment'][:,:,:step]),axis=2)
            renewed=np.concatenate((a['renewed'][:,:,step:],hidden['future_renewal'][:,:,:step]),axis=2)
        x=state.sum(axis=1)[:,None]
        cost=int((a['renewal_cost'][:,None]*plan).sum())*units*S
        bad=np.zeros(S,bool)
        for period in range(P):
            work=plan[:,period,None] if period<H else False
            x=np.where(work,renewed[:,:,period]*units,x+inc[:,:,period]*units)
            cost+=int(x.sum())
            bad|=np.any(x>units*a['condition_limit'][:,None],axis=0)
        require(int(bad.sum())<=d['failures'],'Joint failure limit exceeded')
        costs.append(cost/(units*S))
        treated=treatment(d,a,state,plan)
        if step<T-1:
            if len(z)==1 or hidden is None:
                reason='Supply three precommitted renewal calendars.' if len(z)==1 else 'Authenticated observed increments, renewals and forecasts are required to replay the remaining steps.'
                return dict(passed=None,feasibility_passed=None,category='incomplete' if len(z)==1 else 'private_input_required',objective=None,reason=reason,verified_steps=1)
            state=np.where(treated,hidden['observed_renewal'][:,step,None],state+hidden['observed_increment'][:,step,None])
    # Each rolling subproblem has its own conditional expected cost.
    # Avoid double-counting the overlapping horizons.
    answer=result(costs[0],'initial_conditional_expected_cost')
    answer.update(rolling_costs=costs,verified_steps=T,initial_estimate_adjustment='1/100')
    return answer

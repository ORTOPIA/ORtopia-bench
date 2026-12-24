"""A rail maintenance MPC step with shared crews and joint scenario reliability."""
import json
from fractions import Fraction
import numpy as np
from scipy import sparse
from core import csc_model




def evaluate(d,a,actions):
    n,S,P=a['increments'].shape;H=d['control'];x=a['unit_severity'].mean(axis=1).astype(np.int64)[:,None]
    cost=0;bad=np.zeros((n,S),bool);path=[]
    for t in range(P):
        z=actions[:,t,None] if t<H else np.zeros((n,1),bool)
        x=np.where(z,a['renewed'][:,:,t],x+a['increments'][:,:,t]);bad|=x>a['condition_limit'][:,None];cost+=int(x.sum());path.append(x)
    total=cost+S*int(np.sum(a['renewal_cost'][:,None]*actions));return total,bad,np.stack(path,axis=2)


def structure(d,a):
    n,S,P=a['increments'].shape;H=d['control'];zero=np.zeros((n,H),dtype=int);_,bad,_=evaluate(d,a,zero)
    dates=np.argmax((a['unit_severity'].mean(axis=1)[:,None,None]+a['increments'].cumsum(axis=2))>a['condition_limit'][:,None,None],axis=2)
    return dict(multiple_intervention_dates=H>=4 and d['max_renewals']>=2,multiple_crew_and_parts_limits=bool(min(a['working_time'])<a['labor'].sum() and min(a['parts_budget'])<a['parts'].sum()),
                joint_risk_active_without_intervention=bool(bad.any(axis=0).sum()>d['failures']),
                heterogeneous_condition_deadlines=bool(np.unique(dates[bad]).size>1),random_scenario_paths=bool(np.ptp(a['increments'],axis=1).max()>1),
                finite_joint_scenarios_all_different=len(np.unique(a['increments'].transpose(1,0,2).reshape(S,-1),axis=0))==S,
                renewal_depends_on_observed_mode=bool(np.ptp(a['renewed'],axis=1).max()>0),distinct_severity_and_unit_positions=bool(np.ptp(a['unit_severity'])>1 and np.ptp(a['physical_positions'])>2))


def assemble(d,a):
    n,S,P=a['increments'].shape;H=d['control'];u=np.arange(n*H,dtype='i4').reshape(n,H);start=u.size
    state=start+np.arange(n*S*P,dtype='i4').reshape(n,S,P);miss=state.ravel()[-1]+1+np.arange(S,dtype='i4');nv=int(miss[-1]+1)
    cols=[];rows=[];values=[];R=[];sense=[];off=0
    def add(rhs,sign,*terms):
        nonlocal off
        rhs=np.asarray(rhs,dtype=float).ravel();nrow=len(rhs)
        for rr,col,c in terms:
            cols.append(np.asarray(col,dtype='i4').ravel());rows.append((rr+off).astype('i4').ravel());values.append(np.broadcast_to(c,np.shape(col)).ravel())
        R.append(rhs);sense.append(np.full(nrow,sign,dtype='S1'));off+=nrow
    ar=lambda i:np.arange(i,dtype='i4');init=a['unit_severity'].mean(axis=1);ids=np.broadcast_to(u[:,None,:],(n,S,H));m0=a['increments'].sum(axis=2)+init[:,None]+a['renewed'].max(axis=2)+1
    # Big-M is physical: the time-zero measured condition plus the maximum
    # subsequent deterioration and renewal over this realization.
    for k in range(P):
        new=state[:,:,k].ravel();ix=ar(len(new));old=state[:,:,k-1].ravel() if k else None;inc=a['increments'][:,:,k].astype(float)
        if k==0:inc=inc+init[:,None]
        if k>=H:
            add(inc,b'=',(ix,new,1),(ix,old,-1));continue
        action=ids[:,:,k].ravel();M=m0.ravel();rx=a['renewed'][:,:,k].ravel()
        dep=[] if old is None else [(ix,old,-1)];rev=[] if old is None else [(ix,old,1)]
        add(inc,b'<',(ix,new,1),(ix,action,-M),*dep);add(-inc,b'<',(ix,new,-1),(ix,action,-M),*rev)
        add(rx+M,b'<',(ix,new,1),(ix,action,M));add(M-rx,b'<',(ix,new,-1),(ix,action,M))
    ids2=state.ravel();ix=ar(len(ids2));flags=np.broadcast_to(miss[None,:,None],state.shape).ravel()
    mx=np.broadcast_to(m0[:,:,None],state.shape).ravel();lim=np.broadcast_to(a['condition_limit'][:,None,None],state.shape)
    add(lim,b'<',(ix,ids2,1),(ix,flags,-mx));add([d['failures']],b'<',(np.zeros(S,dtype='i4'),miss,1))
    z=u.ravel();period=np.tile(ar(H),n)
    add(a['working_time'],b'<',(period,z,np.repeat(a['labor'],H)));add(a['parts_budget'],b'<',(period,z,np.repeat(a['parts'],H)))
    add(np.full(n,d['max_renewals']),b'<',(np.repeat(ar(n),H),z,1))
    w=d['spacing'];windows=np.lib.stride_tricks.sliding_window_view(u,w,axis=1);nw=windows.size//w
    add(np.ones(nw),b'<',(np.repeat(ar(nw),w),windows.ravel(),1))
    A=sparse.coo_matrix((np.concatenate(values),(np.concatenate(rows),np.concatenate(cols))),shape=(off,nv)).tocsr()
    obj=np.zeros(nv);obj[z]=np.repeat(a['renewal_cost'],H);obj[ids2]=1/S;typ=np.full(nv,b'C');typ[z]=b'B';typ[miss]=b'B'
    return (A,obj,np.concatenate(sense),np.concatenate(R),typ),(u,state,miss)


def possessions(d,estimate):
    """Solve (22)-(29) by resource pricing with explicit contiguous one-slot bounds."""
    breaks=d['slot_breaks'];prices=d['slot_prices'];setup=d['slot_setup'];minimum=d['minimum_slot'];fixed=d['slot_setup_fee']
    def cost(slots):return sum(max(0,min(b,v)-max(a,u))*p for a,b in slots for u,v,p in zip(breaks,breaks[1:],prices))+len(slots)*fixed
    bounds=[];plans=[]
    for q in range(1,len(prices)+1):
        duration=max(q*minimum,estimate+q*setup)
        if q==1:
            if duration>breaks[-1]:continue
            # For fixed positive length the piecewise-linear single interval
            # objective changes slope only at a tariff or endpoint crossing.
            trial=[[(a,a+duration)] for p in breaks for a in (p,p-duration) if a>=0 and a+duration<=breaks[-1]]
            best=min((cost(z),z) for z in trial);bounds.append(best[0]);plans.append(best);continue
        if duration>breaks[-1]:continue
        left=duration;lower=q*fixed;take=[0]*len(prices)
        for j in np.argsort(prices):
            supply=min(left,breaks[j+1]-breaks[j]);take[j]=supply;left-=supply;lower+=prices[j]*supply
        if left:continue
        bounds.append(lower)
        if q==2:
            # Fill the first and last off-peak bands, then adjacent peak time
            # as required. Enumerating crossings also covers a short cheap band.
            for x in {minimum,duration-minimum,breaks[1],duration-(breaks[-1]-breaks[-2]),take[0]}:
                y=duration-x
                if min(x,y)>=minimum and x+1<=breaks[-1]-y:
                    slots=[(0,x),(breaks[-1]-y,breaks[-1])];plans.append((cost(slots),slots))
    value,slots=min(plans)
    if value!=min(bounds):raise ValueError('No exact certificate for possession allocation')
    return value,slots


def clusters(d,weights,duration):
    """Exact weighted interval DP on the physical chainage grid, for (30)-(37)."""
    U=d['upper_km'];K=d['max_clusters'];small=d['cluster_length_min'];large=d['cluster_length_max'];base=U+1
    on=d['physical_time_per_km_on'];off=d['physical_time_per_km_off'];switch=d['cluster_switch'];setup=d['slot_setup']
    reward=1;limit=K*large;cs=np.r_[0,np.cumsum(weights)];neg=-10**11
    best=K*reward;wincode=used=0
    # With an arbitrary set of prescribed covered positions, the intervals
    # giving the least machine time form a difference-constraint polytope.
    # Integral chainages, length bounds and unit separation give integral
    # vertices. If there is a following inactive cluster, its minimum start is
    # the open limit U+, treated by a strict duration comparison below.
    for first in range(U-small+1):
        vals=np.full((U+1,limit+1),neg,'i8');code=np.zeros_like(vals)
        widths=np.arange(small,min(large,U-first)+1);ends=first+widths
        vals[ends,widths]=cs[ends+1]-cs[first];code[ends,widths]=first*base+ends
        for m in range(1,K+1):
            last_end=np.arange(U+1)[:,None];reach=last_end if m==K else np.maximum(U,last_end+1)
            infimum=setup+m*switch+(on-off)*np.arange(limit+1)+off*(reach-first)
            # Convert the rational bound into an exact inclusive integer limit.
            closed=(np.ones_like(last_end,dtype=bool) if m==K else last_end==U)
            bound=np.where(closed,duration.numerator//duration.denominator,(duration.numerator-1)//duration.denominator)
            scores=np.where(infimum<=bound,vals+(K-m)*reward,neg);j=int(np.argmax(scores));idx=np.unravel_index(j,scores.shape)
            if scores[idx]>best:best=int(scores[idx]);wincode=int(code[idx]);used=m
            if m==K:break
            prefix=np.maximum.accumulate(vals,axis=0);where=np.maximum.accumulate(np.where(vals==prefix,np.arange(U+1)[:,None],0),axis=0)
            saved=np.take_along_axis(code,where,axis=0);vnew=np.full_like(vals,neg);cnew=np.zeros_like(code)
            for width in range(small,large+1):
                left=np.arange(1,U-width+1);end=left+width
                props=prefix[left-1,:-width]+(cs[end+1]-cs[left])[:,None];improves=props>vnew[end,width:]
                vnew[end,width:]=np.where(improves,props,vnew[end,width:])
                cnew[end,width:]=np.where(improves,saved[left-1,:-width]*base**2+(left*base+end)[:,None],cnew[end,width:])
            vals,code=vnew,cnew
    seg=[]
    for _ in range(used):wincode,r=divmod(wincode,base);wincode,l=divmod(wincode,base);seg.append((l,r))
    seg.reverse();time=Fraction(setup+sum(on*(r-l)+switch for l,r in seg)+sum(off*(v-r) for (_,r),(v,_) in zip(seg,seg[1:])))
    if 0<used<K:
        infimum=time+off*(U-seg[-1][1]);eps=Fraction(1) if seg[-1][1]==U else min(Fraction(1,2),(duration-infimum)/(2*off));assert eps>0;time=infimum+off*eps
    else:eps=Fraction(1,2)
    allseg=list(seg)+[(U+eps+j*(small+1),U+eps+j*(small+1)+small) for j in range(K-used)]
    assert time<=duration and best==sum(int(weights[l:r+1].sum()) for l,r in seg)+(K-used)*reward
    return best,allseg,seg,time


def operations(d,a,actions):
    picks=np.flatnonzero(actions[:,0]);U=d['upper_km']
    if not len(picks):return dict(selected_components=0,iterations=[],next_measured_condition_sum=int((a['unit_severity'].mean(axis=1)+a['increments'][:,0,0]).sum()))
    sites=a['physical_positions'][picks].ravel();severity=a['unit_severity'][picks].ravel();estimate=Fraction(12+min(18,len(picks)//8));loops=[]
    while True:
        if estimate+d['slot_setup']>d['slot_breaks'][-1]:
            return dict(selected_components=int(len(picks)),iterations=loops,feedback_status='requested_time_exceeds_entire_possession_horizon',
                        requested_productive_time=str(estimate),maximum_productive_time=d['slot_breaks'][-1]-d['slot_setup'])
        val,slots=possessions(d,estimate);remaining=np.ones(len(sites),bool);low=[]
        for start,end in slots:
            w=np.bincount(sites[remaining],weights=severity[remaining],minlength=U+1).astype(int)
            v,allseg,active,spent=clusters(d,w,Fraction(end-start));served=np.zeros(len(sites),bool)
            for l,r in active:served|=(sites>=l)&(sites<=r)
            remaining&=~served;low.append(dict(objective=v,all_clusters=[[str(x),str(y)] for x,y in allseg],work_drive_setup=str(spent)))
        frac=Fraction(int(severity[remaining].sum()),int(severity.sum()));extra=Fraction(int(remaining.sum())*U*d['physical_time_per_km_on'],len(sites))
        inactive=[[d['slot_breaks'][-1]+1+i*(d['minimum_slot']+1),d['slot_breaks'][-1]+1+i*(d['minimum_slot']+1)+d['minimum_slot']] for i in range(len(d['slot_prices'])-len(slots))]
        loops.append(dict(estimate=str(estimate),middle_cost=str(val),active_slots=[[str(l),str(r)] for l,r in slots],inactive_slots=inactive,clustering=low,
                          uncovered_fraction=str(frac),additional_estimate=str(extra)))
        if not remaining.any() or frac<=extra/Fraction(144):break
        estimate+=extra
    current=a['unit_severity'].astype(int)+a['increments'][:,0,0,None];phys=current[picks].copy().ravel()
    treated=(~remaining).reshape(-1,3);new=np.broadcast_to(a['renewed'][picks,0,0,None],treated.shape)
    phys[~remaining]=new[treated];current[picks]=phys.reshape(-1,3)
    return dict(selected_components=int(len(picks)),treated_units=int((~remaining).sum()),iterations=loops,
                next_measured_condition_sum=str(Fraction(int(current.sum()),3)))


def build(env,d,a):
    spec,(u,state,miss)=assemble(d,a);model=csc_model(env,*spec);model.Params.Method=1
    def read(raw):
        z=raw[u];x=raw[state]
        if np.max(np.abs(z-np.rint(z)))>1e-5:raise ValueError('Fractional intervention calendar')
        actions=np.rint(z).astype('i1');score,bad,physical=evaluate(d,a,actions)
        if np.max(abs(x-physical))>1e-4:raise ValueError('Condition recurrence differs from physical replay')
        result=operations(d,a,actions)
        return dict(renewal=actions,failed_scenarios=bad.any(axis=0).astype('i1'),operational_trace=np.array(json.dumps(result,sort_keys=True)))
    return model,None,read


def verify(d,a,sol):
    n,S,P=a['increments'].shape;H=d['control'];z=sol['renewal'];flags=sol['failed_scenarios']
    if z.shape!=(n,H) or flags.shape!=(S,) or z.dtype.kind not in 'iu' or np.any((z!=0)&(z!=1)):return dict(passed=False,objective=0.)
    value,bad,_=evaluate(d,a,z);failed=bad.any(axis=0);win=np.lib.stride_tricks.sliding_window_view(z,d['spacing'],axis=1)
    ok=(np.array_equal(failed,flags) and failed.sum()<=d['failures'] and np.max(win.sum(axis=2))<=1 and
        np.max(z.sum(axis=1))<=d['max_renewals'] and np.all(a['labor']@z<=a['working_time']) and np.all(a['parts']@z<=a['parts_budget']))
    trace=operations(d,a,z) if ok else None
    ok=ok and json.loads(str(sol['operational_trace']))==trace
    return dict(passed=bool(ok),objective=value/S,expected_cost_numerator=value,scenario_count=S,physical_operations=trace,
                joint_failures=int(failed.sum()),total_interventions=int(z.sum()),interventions_per_period=z.sum(axis=0).tolist())

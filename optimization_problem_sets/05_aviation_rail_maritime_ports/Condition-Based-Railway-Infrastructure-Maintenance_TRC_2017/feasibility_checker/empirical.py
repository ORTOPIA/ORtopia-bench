"""Exact certificate for (1)-(39) of the continuous TIO, slot and clustering model."""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter

def evaluate(x,d):
    assert set(d)=={'rollout'}
    q=lambda u:F(str(u))
    prop=x['native_parameters'];n=len(x['units'])
    nc,np= x['control_periods'],x['prediction_periods']
    freq=x['occurrences'];spacing=x['spacing']
    cap=x['available'];crews=x['work'];limit=x['limit']
    N=len(x['probabilities']);probs=list(map(q,x['probabilities']))
    assert N==5 and all(t==F(1,N)for t in probs)
    assert (nc,np,n)==(5,6,19) and tuple(freq)==(2,1)
    eta=q(x['eta']);assert 0<eta<1
    rows=d['rollout'];total_paths=N**np
    assert len(rows)==sum(N**h for h in range(nc))==781
    assert x['stage_offsets']==[sum(N**h for h in range(k))for k in range(nc+1)]
    sample=q(prop['sample_period']);lower=q(prop['earliest'])
    tar=prop['target_con'];assert len(tar)==n and all(type(u)==int for u in tar)
    p=prop['intervention_cost_upper_index']
    assert p==2 and sample>0 and len(x['gamma'])>p
    coeff=q(prop['lambda_high'])*q(prop['mu_high'])
    pos=[F(2*t['id']-1,2) for t in x['units']]
    profiles=[tuple(u['drift'])for u in x['units']]
    assert len(set(pos))==n and all(len(a)==N and min(a)>0 for a in profiles)
    # Distinct paths share a stress symbol at each step across the entire track.
    def advance(v,h,z,r):
        if z==0:return v+r,h
        if z==1:return 350+v//4+80*h+r//4,h+1
        assert z==2
        return 200+r//5,0

    @lru_cache(None)
    def forecast(v,h,profile,acts,target):
        # Bit r*5^(t-1)+k codes a full path with first shock r, then path k.
        # The sum includes *all* paths, even ones that fail the risk event.
        if not acts:return 1,0
        span=N**(len(acts)-1)
        mask=loss=0
        for r,inc in enumerate(profile):
            y,g=advance(v,h,acts[0],inc)
            suffix,future=forecast(y,g,profile,acts[1:],target)
            loss+=abs(y-target)*span+future
            if y<=limit:mask|=suffix<<(r*span)
        return mask,loss
    clocks=Counter()
    def convert(plan):
        assert len(plan)==n
        A=[[0]*n for _ in range(np)]
        for j,zs in enumerate(plan):
            assert len(zs)==2
            for z,vals in enumerate(zs,1):
                bound=nc*sample+freq[z-1]*spacing[z-1]
                ts=list(map(q,vals))
                assert len(ts)==freq[z-1] and lower<=ts[0] and ts[-1]<=bound,'(7),(8),(10)'
                assert all(t1-t0>=spacing[z-1] for t0,t1 in zip(ts,ts[1:])),'(9) spacing'
                for t in ts:
                    clocks['instants']+=1
                    clocks['fractional']+=int(t.denominator!=1)
                    k=(t/sample+F(1,2))//1
                    if 0<=t<nc*sample and k in range(nc):
                        assert A[k][j]==0,'two interventions rounded to one time'
                        A[k][j]=z
                    else:clocks['unused']+=1
        assert A[-1]==[0]*n
        assert all(sum(crews[w]for w in row)<=cap for row in A),'system resource (3)'
        return A

    def assess(A,state):
        mask=(1<<total_paths)-1;loss=0
        for j,(v,h) in enumerate(state):
            m,ell=forecast(v,h,profiles[j],tuple(row[j]for row in A),tar[j])
            mask &= m;loss+=ell
        safe=mask.bit_count()
        assert F(safe,total_paths)>=eta,'(18),(21) joint node event '+str(safe)
        maint=sum(x['gamma'][z]for row in A for z in row if 1<=z<=p)
        return safe,F(loss,total_paths),maint

    ns=prop['slots'];edge=x['slot_edges'];rate=x['slot_disruption']
    assert len(rate)==ns==2 and len(edge)==ns+1
    stop=edge[-1];slotmax=stop+2*ns*x['slot_min'];setup=x['slot_setup']
    left=q(prop['line_start']);right=q(x['line_length'])
    eps=q(x['cluster_gap']);m=x['clusters'];xi_max=right+2*m*(q(x['cluster_min'])+eps)
    assert min(pos)>=left and max(pos)<=right and m==4
    savings=q(prop['lambda_low']);penalty=q(prop['mu_feedback']);slotfactor=q(prop['lambda_slot'])
    inverse=q(x['off_per_unit']);assert inverse>0
    def time_slots(slots,request):
        assert len(slots)==ns
        intervals=[(q(s['start']),q(s['end'])) for s in slots]
        assert intervals[0][0]>=edge[0] and intervals[-1][1]<=slotmax,'(23),(24)'
        assert all(B+x['slot_gap']<=C for (_,B),(C,_) in zip(intervals,intervals[1:])),'(26)'
        usable=cost=F(0)
        for a,b in intervals:
            assert b-a>=x['slot_min'] and (a>stop or b<=stop),'(25),(28)'
            for j,c in enumerate(rate):
                cost+=c*(max(min(edge[j+1],b),edge[j])-min(max(edge[j],a),edge[j+1]))
            if b<=stop:
                usable+=b-a-setup;cost+=slotfactor*x['slot_fixed']
        assert usable>=request,'(29) productive minutes'
        return intervals,cost,usable
    def cluster(pairs,remain,state,z,budget):
        assert len(pairs)==m
        Q=[tuple(map(q,r)) for r in pairs]
        assert Q[0][0]>=left and Q[-1][1]<=xi_max,'(31),(32)'
        assert all(u-b>=eps for (_,b),(u,_)in zip(Q,Q[1:])),'(34)'
        elapsed=F(setup);off=F(0);obj=F(0);done=set()
        for j,(a,b)in enumerate(Q):
            assert x['cluster_min']<=b-a<=x['cluster_max'],'(33)'
            assert (a<=right)==(b<=right),'(36)'
            if b>right:
                obj+=savings
                continue
            elapsed+=x['productive'][z]*(b-a)+sum(x['ramp'])
            for t in remain:
                if a<=pos[t]<=b:done.add(t);obj+=state[t][0]
            if j+1<m:
                travel=(Q[j+1][0]-b)*inverse
                if Q[j+1][1]>right:off+=travel
                elapsed+=travel
        assert elapsed<=budget,'(37) including inactive successor'
        return done,obj,elapsed,off

    def operate(pack,A,state):
        now=A[0];jobs={str(z)for z in now if z}
        assert set(pack)==jobs,'missing or extra intervention type'
        implemented=[0]*n;traces=[]
        for key in sorted(jobs):
            z=int(key);selected={j for j,u in enumerate(now)if z==u}
            size=len(selected);severity=sum(state[t][0]for t in selected)
            assert size and severity>0,'(38),(39) denominators'
            # Same local estimate as the legacy operating scenario, not a cost.
            one=sum(x['ramp'])+x['productive'][z]
            request=F(x['forecast_transit']+(size*one if size<=x['batch_limit'] else prop['large_batch_minutes']+one*(size-x['batch_limit'])))
            rounds=pack[key]
            assert rounds
            for i,slots in enumerate(rounds):
                intervals,cost,productive=time_slots(slots,request)
                remain=set(selected);low=[]
                for slot,(a,b)in zip(slots,intervals):
                    assert set(slot)=={'start','end','clusters'}
                    if b>stop:
                        assert not slot['clusters'],'unused slot cannot perform work'
                        continue
                    done,obj,elapsed,off=cluster(slot['clusters'],remain,state,z,b-a)
                    remain-=done;clocks['active_slots']+=1
                    clocks['inactive_successor_moves']+=int(off>0)
                    low.append(dict(objective=str(obj),covered=sorted(x['units'][t]['id']for t in done),slot_duration=str(b-a),work_time=str(elapsed),inactive_leg=str(off)))
                residual=F(sum(state[t][0]for t in remain),severity)
                dt=F(len(remain),size)*(right-left)*x['productive'][z]
                again=bool(remain and residual-penalty*dt>0)
                assert again==(i+1<len(rounds)),'(38),(39) feedback'
                traces.append(dict(action=z,slot_objective=str(cost),productive=str(productive),required=str(request),clustering=low,remaining_severity=str(residual),extra_minutes=str(dt)))
                request+=dt
            for j in selected-remain:implemented[j]=z
            clocks['untreated']+=len(remain)
        return implemented,traces

    initial=tuple((u['con'],u['aux'])for u in x['units'])
    frontier=[initial];stages=[];root=None;index=0
    for depth in range(nc):
        nxt=[];risks=[];scores=[]
        for state in frontier:
            row=rows[index];assert set(row)=={'times','execution'}
            A=convert(row['times'])
            good,deg,maint=assess(A,state)
            obj=deg+coeff*maint
            executed,trace=operate(row['execution'],A,state)
            if not index:
                root=dict(upper_level_expectation=str(obj),mean_absolute_degradation=str(deg),maintenance_cost=str(maint),joint_probability=str(F(good,total_paths)),slot_and_cluster_results=trace)
            risks.append(good);scores.append(obj);index+=1
            # Receding horizon: apply only covered units in the first period.
            # The observed next stress is shared by all 19 units. No lookahead.
            for r in range(N):
                post=tuple(advance(v,h,executed[j],profiles[j][r])for j,(v,h)in enumerate(state))
                if depth+1<nc:nxt.append(post)
                else:clocks['last_updates']+=1
        stages.append(dict(decision_nodes=len(frontier),minimum_good_paths=min(risks),maximum_good_paths=max(risks),minimum_high_level=float(min(scores)),maximum_high_level=float(max(scores))))
        frontier=nxt
    assert index==len(rows)
    return dict(value=float(F(root['upper_level_expectation'])),root=root,stages=stages,row_count=index,scenario_paths_per_solve=total_paths,full_joint_paths_assessed=total_paths*index,statistics=dict(clocks),optimality_checked=False)

def check(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0478' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
            raise ValueError("Wrong instance or candidate digest")
        if packet['scope']!='native':raise ValueError('Wrong model scope')
        r=evaluate(json.loads(raw),packet['decisions'])
        assert isinstance(r,dict) and 'value'in r
        if r['value'] is not None:assert math.isfinite(float(r['value']))
        if 'native'=='batch':assert r['value'] is None and int(r['row_count'])>0
        json.dumps(r,allow_nan=False)
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError) as exc:
        return {'passed':False,'category':'invalid_candidate','reason':str(exc)[:320]or 'Invalid original-model submission'}
    r=dict(r)
    if 'native'=='blocked':
        assert r['value'] is None
        r.update(passed=False,category='certified_conflict',certificate_checked=True,optimality_checked=False,scope='model inconsistency certificate')
    else:
        r.update(passed=True,category='verified',scope='native')
        r.setdefault('optimality_checked',False)
    return r

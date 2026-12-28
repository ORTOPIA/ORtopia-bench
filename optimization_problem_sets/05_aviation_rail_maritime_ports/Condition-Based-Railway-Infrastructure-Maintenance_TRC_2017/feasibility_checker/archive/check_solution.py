"""Independent finite enumeration and exact primary-row checks for the railway controls."""
from fractions import Fraction as F
from itertools import product


def one_period_certificate(options,crew,probability,threshold):
    """For each risk reduction count, cheapest sorted increments certify the assigned crew capacity."""
    groups={-1:[],0:[],1:[]};base=0;risk=0
    for (yes,treated),(no,untreated) in options:
        assert treated in (probability,1) and untreated in (probability,1)
        risk+=int(untreated<1);base+=no
        groups[int(untreated<1)-int(treated<1)].append(yes-no)
    sums={}
    for change,values in groups.items():
        prefix=[0]
        for cost in sorted(values)[:crew]:prefix.append(prefix[-1]+cost)
        sums[change]=prefix
    possible=[]
    for worse,cw in enumerate(sums[-1]):
        for same,cs in enumerate(sums[0]):
            for improve,ci in enumerate(sums[1]):
                if worse+same+improve<=crew and probability**(risk+worse-improve)>=threshold:
                    possible.append(base+cw+cs+ci)
    return min(possible)


def certify_high(d,conditions,answer,*,explicit_trace=False):
    h=d['control_horizon'];n=d['components'];crew=d['crew_capacity'];eta=F(d['risk_budget_numerator'],d['risk_budget_denominator'])
    probabilities=[F(x) for x in d['mode_probabilities']]
    data=[]
    for j in range(n):
        opts=[]
        for t in range(h+1):
            cost=0;mass=0
            for mode,pm in enumerate(probabilities):
                speed=d['slow_increment'][j]+mode*d['fast_extra'][j]
                pred=[conditions[j]+(k+1)*speed if t==h or k<t else d['renewed'][j]+mode+(k-t)*speed
                      for k in range(d['prediction_horizon'])]
                cost+=pm*(sum(abs(x-d['reference_condition'][j]) for x in pred)+int(t<h)*d['lambda']*d['mu']*d['cost_per_renewal'][j])
                if max(pred)<=d['condition_limits'][j]:mass+=pm
            opts.append((cost,mass))
        data.append(opts)
    assert answer['feasible']
    def half(inds):
        choices={}
        for seq in product(range(h+1),repeat=len(inds)):
            loads=tuple(seq.count(t) for t in range(h))
            if max(loads)>crew:continue
            cost=0;mass=F(1)
            for j,t in zip(inds,seq):
                v,q=data[j][t];cost+=v;mass*=q
            if mass>=eta:
                key=(loads,mass)
                if key not in choices or cost<choices[key]:choices[key]=cost
        return choices
    if h==1 and n>=500:
        opt=one_period_certificate(data,crew,probabilities[0],eta)
    else:
        left,right=half(list(range(n//2))),half(list(range(n//2,n)))
        opt=min(lv+rv for (lc,lp),lv in left.items() for (rc,rp),rv in right.items()
            if all(a+b<=crew for a,b in zip(lc,rc)) and lp*rp>=eta)
    plan=answer['actions'];assert len(plan)==n and all(isinstance(t,int) and 0<=t<=h for t in plan)
    value=0;mass=F(1)
    for j,t in enumerate(plan):value+=data[j][t][0];mass*=data[j][t][1]
    assert max(plan.count(t) for t in range(h))<=crew and mass==F(answer['joint_mass'])>=eta
    assert value==opt
    if not explicit_trace:
        assert opt==F(answer['objective'])
    return dict(objective=str(opt),reachable_action_images=(h+1)**n,joint_mass=str(mass))


def rail_lower_check(d,row,subset,xs,w,*,issues=None):
    tr=d['physical_track'];m=d['machine'];p=d['possession'];high={}

    mid,low=row['middle'],row['low'];t=[tuple(map(F,z)) for z in mid['slots']]
    end=F(p['time_breaks_hours'][-1]);times=list(map(F,p['time_breaks_hours']))
    assert len(t)==p['possible_slots']==len(times)-1 and t[0][0]>=times[0]
    assert t[-1][1]<=end+2*len(t)*p['min_slot_hours']
    assert all(b-a>=p['min_slot_hours'] and (a>end or b<=end) for a,b in t)
    assert all(b+F(p['time_epsilon'])<=c for (_,b),(c,_) in zip(t,t[1:]))
    active=[(a,b) for a,b in t if b<=end];estimate=F(mid['estimated_maintenance_hours'])
    assert sum(b-a-p['setup_hours'] for a,b in active)>=estimate
    fee=p['slot_weight']*p['slot_setup_cost']
    payment=sum(r*max(0,min(b,z)-max(a,y)) for a,b in t for y,z,r in zip(times,times[1:],p['traffic_disruption_per_hour']))+fee*len(active)
    lower=min(r*fee+min(p['traffic_disruption_per_hour'])*max(r*p['min_slot_hours'],estimate+r*p['setup_hours']) for r in range(1,len(t)+1))
    assert payment==lower==F(mid['objective']) and len(active)==1
    c=[tuple(map(F,z)) for z in low['clusters']];L,U=F(tr['min_km']),F(tr['max_km']);eps=F(m['km_epsilon'])
    assert len(c)==m['possible_clusters'] and c[0][0]>=L and c[-1][1]<=U+2*len(c)*(m['minimum_km']+eps)
    assert all(m['minimum_km']<=b-a<=m['maximum_km'] and (a<=U)==(b<=U) for a,b in c)
    assert all(b+eps<=e for (_,b),(e,_) in zip(c,c[1:]))
    located=[(a,b) for a,b in c if b<=U]
    consumed=F(p['setup_hours'])+sum((b-a)/F(m['speed_on_kmh'])+F(m['on_hours'])+F(m['off_hours']) for a,b in located)
    consumed+=sum((e-b)/F(m['speed_off_kmh']) for (_,b),(e,_) in zip(c,c[1:]) if b<=U)
    assert consumed<=active[0][1]-active[0][0] and consumed==F(row['feedback']['time_used'])
    hit=[j for j in subset if any(a<=xs[j]<=b for a,b in located)]
    assert hit==subset==low['covered_units'] and all(w[j]>=0 for j in hit)
    piv=low['separated_units'];assert len(set(piv))==len(piv) and all(j in subset for j in piv)
    assert all(abs(xs[a]-xs[b])>m['maximum_km'] for p0,a in enumerate(piv) for b in piv[:p0])
    total=sum(w[j] for j in subset);rew=m['inactive_cluster_reward']
    assert total>0 and row['feedback']['remaining_fraction']==row['feedback']['additional_estimate']==0
    achieved=total+rew*(len(c)-len(located));upper=[]
    for r in range(len(c)+1):
        miss=0 if r>=len(piv) else sum(sorted(w[j] for j in piv)[:len(piv)-r])
        upper.append((total-miss if r else 0)+rew*(len(c)-r))
    assert max(upper)==achieved
    if issues is None:assert achieved==F(low['objective'])
    elif achieved!=F(low['objective']):issues.append(f'Cluster cost differs from {achieved}')
    high.update(slot_value=str(payment),cluster_value=str(achieved),real_work_hours=str(consumed))


def run_indexed_track(d,candidate):
    import hashlib,itertools
    import numpy as np
    from fractions import Fraction as F
    from itertools import product
    inp=d['indexed_inputs'];n=d['components'];h=d['prediction_horizon']
    if (d['control_horizon'],d['mode_probabilities'],d['lambda'],d['mu'],d['crew_capacity'],inp['occurrence_limit'],inp['reference_condition'])!=(1,['3/4','1/4'],1,1,3,1,0):
        raise ValueError('invalid intervention or persistent mode family')
    def column(field):
        lo,hi=inp[field]
        raw=hashlib.shake_256(('rail-condition/'+str(d['metadata']['seed'])+'/'+field).encode()).digest(n)
        return lo+np.frombuffer(raw,dtype='u1').astype(np.int32)%(hi-lo+1)
    initial,renew,slow,extra,cost=map(column,['initial','renewed','slow_increment','fast_extra','cost_per_renewal'])
    limit=initial+h*(slow+extra)+slow+inp['ordinary_additional_margin']
    flagged=inp['flagged']
    if len(flagged)!=len(set(flagged)) or any(type(i) is not int or not 0<=i<n for i in flagged):raise ValueError('invalid flagged components')
    limit[flagged]=initial[flagged]+h*(slow[flagged]+extra[flagged])+inp['flagged_limit_offset']
    ratio=F(d['risk_budget_numerator'],d['risk_budget_denominator'])
    current=initial.copy();ever=np.zeros(n,dtype=bool);days=[];checks=[]
    if candidate is not None and (candidate['instance_id']!=d['metadata']['instance_id'] or candidate['status'] not in ('certified_two_day_source_execution','completed') or len(candidate['days'])!=d['execution_days']):
        raise ValueError('wrong execution or identification')
    def digest(a):return hashlib.sha256(a.astype('<i4',copy=False).tobytes()).hexdigest()
    explicit_issues=[]
    for day in range(d['execution_days']):
        # Each trajectory keeps the same mode for its full prediction horizon.
        # Accumulate the original costs in quarters without floating arithmetic.
        costs=[];faults=[]
        for treated in (False,True):
            total=np.zeros(n,dtype=np.int64);bad=[]
            for mode,weight in ((0,3),(1,1)):
                inc=slow+mode*extra;cond=current
                for tick in range(h):
                    cond=renew+mode if treated and tick==0 else cond+inc
                    total+=weight*cond
                bad.append(cond>limit)
            if np.any(bad[0]):raise ValueError('a slow trajectory exceeds its condition tolerance')
            if treated:total+=4*cost
            costs.append(total);faults.append(bad[1])
        difference=costs[1]-costs[0];shift=faults[0].astype(np.int8)-faults[1]
        start=int(faults[0].sum());baseline=int(costs[0].sum())
        groups={}
        for grp in (-1,0,1):
            ix=np.flatnonzero(shift==grp)
            if len(ix):


                # For a fixed group cardinality its cheapest costs are an
                # independent lower bound for any crew assignment.
                groups[grp]=np.sort(difference[ix])[:d['crew_capacity']].tolist()
            else:groups[grp]=[]
        choices=[]
        for ku,kn,kd in product(*(range(len(groups[j])+1) for j in (-1,0,1))):
            if ku+kn+kd>3 or F(3,4)**(start+ku-kd)<ratio:continue
            take=groups[-1][:ku]+groups[0][:kn]+groups[1][:kd]
            objective=baseline+sum(take)
            choices.append((objective,sorted(take)))
        if not choices:raise ArithmeticError('no feasible renewal plan')
        best,picks=min(choices)
        if candidate is not None:
            proposal=candidate['days'][day]
            explicit=candidate['status']=='completed'
            picks=proposal['selected_components'] if explicit else proposal['strategic']['renew_components']
            if any(type(i) is not int or i<0 or i>=n for i in picks) or len(picks)!=len(set(picks)) or len(picks)>3:
                raise ValueError('renewal assignment or global crew budget')
            actual=baseline+sum(int(difference[i]) for i in picks)
            if actual!=best:
                if not explicit:raise ValueError('nonoptimal strategic intervention')
                explicit_issues.append(f'Day {day}: strategic cost {F(actual,4)} above {F(best,4)}')
        risk=start-sum(int(shift[i]) for i in picks)
        if F(3,4)**risk<ratio:raise ValueError('joint condition-risk budget')
        high=dict(feasible=True,objective=str(F(best,4)),renew_components=picks,joint_mass=str(F(3,4)**risk),crew_load=len(picks))
        step=dict(day=day+1,strategic=high,measured_mean_sha256=digest(current))
        subset=sorted(3*j+u for j in picks for u in range(3))
        xs={a:F(300*a,3*n-1) for a in subset}
        w={a:F(int(current[a//3]))+(F((a%3)-1,4) if not ever[a//3] else 0) for a in subset}


        if explicit:
            if F(proposal['strategic_objective'])!=F(actual,4):
                explicit_issues.append(f'Day {day}: strategic objective differs from recomputation')
            if (proposal['day']!=day
                or F(proposal['success_probability'])!=F(high['joint_mass'])
                or len(proposal['lower_calls'])!=int(bool(subset))):
                raise ValueError('Strategic table or lower call count')
            if subset:
                # Generate only the independent lower-bound witness and
                # the published estimate. All slots and clusters are taken
                # verbatim from the submitted execution.
                call=proposal['lower_calls'][0]
                m=d['machine'];p=d['possession']
                separated=[];witness=[]
                for j in subset:
                    if not separated or xs[j]>xs[separated[-1]]+m['maximum_km']:
                        separated.append(j)
                        witness.append([xs[j],xs[j]+m['minimum_km']])
                    else:witness[-1][1]=max(witness[-1][1],xs[j])
                if len(witness)!=m['possible_clusters'] or len(call['clusters'])!=1 or len(call['cluster_objectives'])!=1:
                    raise ValueError('Unsupported estimate shape')
                effort=lambda c:(sum((b-a)/F(m['speed_on_kmh'])+F(m['on_hours'])+F(m['off_hours']) for a,b in c)
                                      +sum((e-b)/F(m['speed_off_kmh']) for (_,b),(e,_) in zip(c,c[1:])))
                if F(call['E'])!=effort(witness) or call['remaining_units']!=[]:
                    raise ValueError('Incorrect workload estimate or unfinished service')
                clusters=call['clusters'][0]
                used=F(p['setup_hours'])+effort([tuple(map(F,r)) for r in clusters])
                proposal=dict(middle=dict(slots=call['slots'],estimated_maintenance_hours=call['E'],objective=call['possession_cost']),
                              low=dict(clusters=clusters,covered_units=call['covered_units'],separated_units=separated,objective=call['cluster_objectives'][0]),
                              feedback=dict(time_used=used,remaining_fraction=0,additional_estimate=0))
        elif proposal['day']!=day+1 or proposal['strategic']!=high or proposal['measured_mean_sha256']!=step['measured_mean_sha256']:raise ValueError('strategic objective, risk, or measurement')
        if subset:rail_lower_check(d,proposal,subset,xs,w,issues=explicit_issues if explicit else None)
        current=current+slow
        current[picks]=renew[picks]
        ever[picks]=True
        step['after_mean_sha256']=digest(current)
        if candidate is not None and not explicit and proposal['after_mean_sha256']!=step['after_mean_sha256']:raise ValueError('measured physical transition differs')
        days.append(step);checks.append(dict(action_coordinates=n,joint_mass=high['joint_mass'],objective=high['objective']))
    if candidate is not None:
        if candidate['completed_days']!=len(days) or candidate['lower_call_count']!=sum(bool(day['strategic']['renew_components']) for day in days):raise ValueError('operation count')
        if explicit_issues:
            return dict(passed=False,feasibility_passed=True,optimality_passed=False,
                        reason='; '.join(explicit_issues),verification_scope='Physical actions, risk, slot and cluster constraints only')
        return dict(passed=True,strategic_and_operational_checks=checks)


def check(d,s):
    if d.get('layout')=='indexed_single_track':return run_indexed_track(d,s)
    assert s['instance_id']==d['metadata']['instance_id']
    tr=d['physical_track'];u=tr['units'];xs=[F(v['km']) for v in u];w=[F(v['initial_severity']) for v in u]
    m=d['machine'];p=d['possession'];checks=[]
    assert len(s['days'])==s['completed_days']==d['execution_days']
    for k,row in enumerate(s['days'],1):
        mean=[sum(x for x,v in zip(w,u) if v['component']==j)/sum(v['component']==j for v in u) for j in range(d['components'])]
        assert mean==list(map(F,row['measured_mean'])) and row['day']==k
        high=certify_high(d,mean,row['strategic'])
        subset=[i for i,v in enumerate(u) if row['strategic']['actions'][v['component']]==0]
        if subset:
            mid,low=row['middle'],row['low'];t=[tuple(map(F,z)) for z in mid['slots']]
            end=F(p['time_breaks_hours'][-1]);times=list(map(F,p['time_breaks_hours']))
            assert len(t)==p['possible_slots']==len(times)-1 and t[0][0]>=times[0]
            assert t[-1][1]<=end+2*len(t)*p['min_slot_hours']
            assert all(b-a>=p['min_slot_hours'] and (a>end or b<=end) for a,b in t)
            assert all(b+F(p['time_epsilon'])<=c for (_,b),(c,_) in zip(t,t[1:]))
            active=[(a,b) for a,b in t if b<=end];estimate=F(mid['estimated_maintenance_hours'])
            assert sum(b-a-p['setup_hours'] for a,b in active)>=estimate
            fee=p['slot_weight']*p['slot_setup_cost']
            payment=sum(r*max(0,min(b,z)-max(a,y)) for a,b in t for y,z,r in zip(times,times[1:],p['traffic_disruption_per_hour']))+fee*len(active)
            lower=min(r*fee+min(p['traffic_disruption_per_hour'])*max(r*p['min_slot_hours'],estimate+r*p['setup_hours']) for r in range(1,len(t)+1))
            assert payment==lower==F(mid['objective']) and len(active)==1
            c=[tuple(map(F,z)) for z in low['clusters']];L,U=F(tr['min_km']),F(tr['max_km']);eps=F(m['km_epsilon'])
            assert len(c)==m['possible_clusters'] and c[0][0]>=L and c[-1][1]<=U+2*len(c)*(m['minimum_km']+eps)
            assert all(m['minimum_km']<=b-a<=m['maximum_km'] and (a<=U)==(b<=U) for a,b in c)
            assert all(b+eps<=e for (_,b),(e,_) in zip(c,c[1:]))
            located=[(a,b) for a,b in c if b<=U]
            consumed=F(p['setup_hours'])+sum((b-a)/F(m['speed_on_kmh'])+F(m['on_hours'])+F(m['off_hours']) for a,b in located)
            consumed+=sum((e-b)/F(m['speed_off_kmh']) for (_,b),(e,_) in zip(c,c[1:]) if b<=U)
            assert consumed<=active[0][1]-active[0][0] and consumed==F(row['feedback']['time_used'])
            hit=[j for j in subset if any(a<=xs[j]<=b for a,b in located)]
            assert hit==subset==low['covered_units'] and all(w[j]>=0 for j in hit)
            piv=low['separated_units'];assert len(set(piv))==len(piv) and all(j in subset for j in piv)
            assert all(abs(xs[a]-xs[b])>m['maximum_km'] for p0,a in enumerate(piv) for b in piv[:p0])
            total=sum(w[j] for j in subset);rew=m['inactive_cluster_reward']
            assert total>0 and row['feedback']['remaining_fraction']==row['feedback']['additional_estimate']==0
            achieved=total+rew*(len(c)-len(located));upper=[]
            for r in range(len(c)+1):
                miss=0 if r>=len(piv) else sum(sorted(w[j] for j in piv)[:len(piv)-r])
                upper.append((total-miss if r else 0)+rew*(len(c)-r))
            assert max(upper)==achieved==F(low['objective'])
            high.update(slot_value=str(payment),cluster_value=str(achieved),real_work_hours=str(consumed))
        w=[F(d['renewed'][v['component']]) if j in subset else weight+d['slow_increment'][v['component']] for j,(v,weight) in enumerate(zip(u,w))]
        assert w==list(map(F,row['after_measurement']));checks.append(high)
    return dict(instance_id=s['instance_id'],passed=True,checks=checks)

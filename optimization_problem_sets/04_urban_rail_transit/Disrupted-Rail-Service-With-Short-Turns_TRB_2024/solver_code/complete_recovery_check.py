"""Check full route/vehicle/event coverage before the existing independent OD replay."""
import math,heapq
import numpy as np

class InitialOrderViolation(ValueError):
    """The submitted timetable violates the initial service sequence."""

def check_complete(d,jobs,res,baseline,evaluate,legacy_validate,tol=1e-5):
    checks=0
    def req(ok,msg,error=ValueError):
        nonlocal checks
        checks+=1
        if not ok:raise error(msg)
    def equal(a,b,msg):
        aa=np.asarray(a,dtype=float);bb=np.asarray(b,dtype=float)
        req(aa.shape==bb.shape and bool(np.all(np.isfinite(aa))) and bool(np.all(np.isfinite(bb))) and bool(np.all(np.abs(aa-bb)<=tol)),msg)
    try:
        z=d['completed_model_data'];T=z['T0_s'];end=T+z['disruption_s'];turn=z['turn_s'];dwell=z['dwell_s'];H=d['operational_parameters']['admissible_headways_s']
        req(len(jobs)>0 and len({j['id'] for j in jobs})==len(jobs),'Unique complete service IDs')
        byid={j['id']:j for j in jobs};fleets=[[],[]];partial_ids=set();expected_events=[]
        for r in [0,1]:
            kp=z['initial_disrupted_counts'][r];bars=z['initial_earliest_turn_s'][r]
            req(len(bars)==kp,'All initial disrupted availability values')
            # Service index k follows the control-station departure time in each direction.
            services=sorted((j for j in jobs if j['agent']==r),key=lambda j:j['eta'])
            req(len(services)>=kp and all((j['phase']=='partial')==(k<kp) for k,j in enumerate(services)),
                f'Direction {r}: the first {kp} departures must be the initial disrupted services', InitialOrderViolation)
            partial=services[:kp]
            req([j['initial_index'] for j in partial]==list(range(kp)),
                f'Direction {r}: initial disrupted services must depart exactly once in index order', InitialOrderViolation)
            for index in range(kp,z['fleet_by_side'][r]):
                heapq.heappush(fleets[r],(T-z['depot_initial_stagger_s'][r][index-kp],f'{r}-{index}'))
            for j in partial:
                k=j['initial_index'];req(j['vehicle']==f'{r}-{k}','Initial disrupted physical vehicle identity');partial_ids.add(j['id'])
                heapq.heappush(fleets[r],(j['times'][-1]+z['depot_shunt_s'][r],j['vehicle']))
        for j in jobs:
            r=j['agent'];phase=j['phase'];req(r in [0,1] and phase in ['partial','loop','regular'],'Legal direction and phase')
            if phase=='partial':expected=list(range(9,-1,-1)) if r==0 else list(range(10,16))
            elif phase=='loop':expected=list(range(10))+list(range(9,-1,-1)) if r==0 else list(range(15,9,-1))+list(range(10,16))
            else:expected=list(range(15,-1,-1)) if r==0 else list(range(16))
            req(j['path']==expected and len(j['times'])==len(expected),'Complete legal route and visit times')
            req(all(math.isfinite(t) for t in j['times']) and math.isfinite(j['eta']),'Finite complete timing')
            if phase=='partial':
                equal(j['times'][0],j['eta'],'Initial control-node departure')
            elif phase=='loop':
                equal(j['times'][10 if r==0 else 6],j['eta'],'Loop control-node departure');equal(j['origin'],j['times'][0],'Loop origin time')
                req(j['eta']-turn-dwell<end,'Short-turn phase selection')
            else:
                equal(j['eta'],j['times'][0]+z['regular_prefix_eta_s'][r],'Regular control-node departure');equal(j['origin'],j['times'][0],'Regular origin time')
                req(j['eta']-turn-dwell>=end,'Regular phase selection')
            if phase!='regular':equal(j['turn_interval'],[j['eta']-dwell-turn,j['eta']-dwell],'Full physical turning interval')
            for k,t in enumerate(j['times']):
                req(t>=T-tol,'No recovery event before initial state')
                direction=1-r if phase=='loop' and k<(10 if r==0 else 6) else r
                expected_events.append((t,j['id'],k,direction,j['path'][k]))
        for j in sorted((j for j in jobs if j['id'] not in partial_ids),key=lambda j:(j['times'][0],j['agent'],j['eta'])):
            side=0 if j['path'][0]==0 else 1;req(bool(fleets[side]),'Real physical inventory at origin');ready,vehicle=heapq.heappop(fleets[side])
            if j['vehicle']!=vehicle:
                supplied=next((time for time,vid in fleets[side] if vid==j['vehicle']),None)
                if supplied is not None and supplied>ready+tol:
                    return dict(passed=False,category='constraint_violation',all_tex_groups_checked=False,
                                coverage_checks=checks,errors=['FIFO physical fleet selection'],
                                fleet_order_violation=dict(departure=j['times'][0],depot=side,
                                    earliest_vehicle=vehicle,earliest_ready=ready,
                                    submitted_vehicle=j['vehicle'],submitted_ready=supplied))
            req(j['vehicle']==vehicle,'FIFO physical fleet selection');equal(j['ready'],ready,'Original physical vehicle availability')
            req(j['times'][0]>=ready-tol,'Vehicle ready before first departure')
            destination=0 if j['path'][-1]==0 else 1;heapq.heappush(fleets[destination],(j['times'][-1]+z['depot_shunt_s'][destination],vehicle))
        expected_events.sort();events=res['events'];req(len(events)==len(expected_events),'Complete event trace')
        for e,expected in zip(events,expected_events):
            equal(e['time'],expected[0],'Every event time');req((e['job'],e['visit'],e['direction'],e['station'])==expected[1:],'Every event identity and order')
            for key in ['prior_queue','arrivals','queue_before','boarded','load','left_queue']:
                values=e[key];req(len(values)==16 and all(math.isfinite(v) for v in values),'Complete finite OD vectors: '+key)
        # Recompute initial normal-service state and every recovery reference.
        base_jobs=baseline(d);before=evaluate(d,base_jobs,normal=True,cutoff=T)
        equal(z['initial_queues'],before['queues_at_cutoff'],'Full baseline-derived initial queues')
        base=evaluate(d,base_jobs,normal=True);reference={(j['agent'],j['eta']):j for j in base_jobs}
        actual_left={}
        for e in events:actual_left.setdefault(e['job'],{})[str(e['station'])]=sum(e['left_queue'])
        termination=res['termination'];req(len(termination)==2 and {t['agent'] for t in termination}=={0,1},'Both recovery endpoints')
        for term in termination:
            r=term['agent'];j=byid[term['job']];req(j['agent']==r and j['phase']=='regular','Regular final recovery service')
            req(j['eta']==max(k['eta'] for k in jobs if k['agent']==r),'No unreported services after recovery endpoint')
            original=reference[r,j['eta']];req(j['path']==original['path'],'Recovery full reference route');equal(j['times'],original['times'],'Recovery complete reference trajectory')
            bounds=base['left'][original['id']];actual=actual_left[j['id']]
            req(set(bounds)==set(actual)==set(term['baseline_left'])==set(term['actual_left']),'Every terminal station queue')
            for station in bounds:
                equal(term['baseline_left'][station],bounds[station],'Original baseline queue reference');equal(term['actual_left'][station],actual[station],'Actual terminal queue from full trace')
                req(actual[station]<=bounds[station]+tol,'Recovery queue dominance')
        # Legacy validator independently recalculates all OD arrivals, sharing,
        # load/queue updates, station headways, durations, and all cost terms.
        business=legacy_validate(d,jobs,res);req(business['passed'],'Full OD/geometry/cost replay: '+str(business.get('errors')))
        equal(res['remaining_onboard'],0,'No passenger discarded at final service')
        return {'passed':True,'all_tex_groups_checked':True,'coverage_checks':checks,'all_service_events':len(events),'all_initial_physical_vehicles':sum(z['fleet_by_side']),
                'business_replay':business,'tolerance':tol,'scope':'Complete routes, initial/FIFO physical vehicle chains, every event and OD vector, independently regenerated normal reference and recovered terminal queues plus full source-formula business replay'}
    except InitialOrderViolation as exc:
        return {'passed':False,'category':'constraint_violation','all_tex_groups_checked':False,
                'coverage_checks':checks,'errors':[str(exc)]}
    except (KeyError,ValueError,TypeError,IndexError,OverflowError) as exc:return {'passed':False,'all_tex_groups_checked':False,'coverage_checks':checks,'errors':[str(exc)]}

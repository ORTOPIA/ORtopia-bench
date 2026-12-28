"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
from pathlib import Path
import json, sys, hashlib
HERE=Path(__file__).resolve().parent
SOLVER=HERE.parent/'solver_code'

def _compact_counterexample(d, rows):
    """Replay a submitted prefix until a strict dispatch violation is found.

    Only move-free prefixes are used. The event engine rebuilds the live
    vehicle state, and the independent menu verifier certifies all options.
    Never treat a matching prefix as evidence of full feasibility.
    """
    from fractions import Fraction
    from event43 import World
    from independent_routes43 import LineNetwork, event_menu

    def incomplete(reason):
        return dict(passed=None, feasibility_passed=None, check_completed=False,
                    category='unsupported_trace', reason=reason)

    if len(rows)!=4 or any(not isinstance(r,dict) or type(r.get('sigma')) is not int
                           or type(r.get('w_min')) is not int for r in rows):
        return incomplete('Expected four histories indexed by integer sigma and w_min')
    branches={(r['sigma'],r['w_min']):r for r in rows}
    if set(branches)!={(k,w) for k in (1,-1) for w in (0,1)}:
        return incomplete('Dispatch histories require distinct signs +/-1 and floors 0/1')
    if ('parked_fleet' in d and not d.get('open_exit_legs') and not any(v['tour'] for v in d['fleet'])):
        from check_events43 import verify
        from math import isclose
        eq=lambda x,y:isclose(float(x),float(y),abs_tol=1e-10,rel_tol=0)
        for sign in (1,-1):
            trace=branches[sign,0]
            if not trace.get('p2') or any(x.get('moves')!=[] or x['W']!=[[0,0],[0,0]] for x in trace['p2']):
                continue
            # Rebuild a deterministic no-relocation history solely to test
            # the submitted prefix. Require independent route/option checks,
            # and never extrapolate after the first differing action.
            reference=World(d,sign,0).run()
            if (reference['halt'] or reference['relocation_movements'] or
                    len(reference['relocations'])!=len(trace['p2'])):continue
            if any(not eq(stage['time'],source['time']) or stage['epoch']!=source['epoch']
                   or stage['W']!=source['result']['optimum']['W'] or stage['y']!=source['idle']
                   for stage,source in zip(trace['p2'],reference['relocations'])):continue
            if not verify(d,reference).get('passed'):continue
            rides={(r['job'],r['action']):r for r in reference['riding_events']}
            for j,(event,row) in enumerate(zip(trace['events'],reference['dispatches'])):
                if (event['id']!=row['request'] or event['origin']!=row['origin'] or event['destination']!=row['destination']
                        or not eq(event['time'],row['time']) or event['induced'] is not False):break
                mode=event['mode'].lower()
                costs={choice['mode']:choice['score'] for choice in row['menu']}
                if mode!=row['mode']:
                    if mode not in costs or costs[mode]<=row['score']:break
                    return dict(passed=False,feasibility_passed=False,category='constraint_violation',
                                reason=f"Event {j+1} {event['id']}, sign={sign}, W_min=0: {mode.upper()} costs {float(costs[mode])}, mandatory minimum {row['mode'].upper()} costs {float(row['score'])}",
                                verification_scope='Registered dispatch rule with matching physical prefix')
                ride=event['ride']
                if (not (event['vehicle']==ride['vehicle']==row['assigned'])
                        or event.get('entry')!=row['entry'] or event.get('exit')!=row['exit']
                        or ride['origin']!=row['selected_ride_origin'] or ride['destination']!=row['selected_ride_destination']
                        or row['actual_inserted_route']!=[(row['request'],'p'),(row['request'],'d')]
                        or not eq(ride['pickup'],rides[row['request'],'p']['t'])
                        or not eq(ride['dropoff'],rides[row['request'],'d']['t'])):break
    if 'parked_fleet' in d or d.get('open_exit_legs') or any(v['tour'] for v in d['fleet']):
        return incomplete('Nonempty initial tours or reserved fleet need full event certificates')

    class StopReplay(Exception):
        pass

    class Prefix(World):
        def relocate(self):
            # No position, job or waiting time changes on a zero-flow step.
            stage=trace['stages'][self.h]
            if (stage['epoch']!=self.h or Fraction(stage['time'])!=self.t
                    or stage['W']!=[[0,0],[0,0]]):
                raise StopReplay
            self.h+=1

        def dispatch(self,evt,return_leg=False):
            idx=len(self.log)
            actual=trace['events'][idx]
            if (actual['id']!=evt['root'] or actual['induced'] is not return_leg
                    or Fraction(actual['time'])!=self.t):
                raise StopReplay
            super().dispatch(evt,return_leg)
            if self.halt:
                raise StopReplay
            expected=self.log[-1]
            mode=actual['mode'].lower()
            if expected['mode']!=mode:
                # Inspect the registered policy's minimum over the fastest
                # option in each mode. An omitted menu or tie is inconclusive.
                event_menu(network,expected,self.sign)
                costs={m['mode']:m['score'] for m in expected['menu']}
                if mode not in costs or costs[mode]<=expected['score']:
                    raise StopReplay
                self.witness=dict(passed=False, feasibility_passed=False,
                    category='constraint_violation', objective_verified=False,
                    reason=(f"Dispatch sign={self.sign}, W_min=0, request {evt['id']} "
                            f"at event {idx+1}: selected {mode.upper()} costs {costs[mode]}; "
                            f"the required minimum {expected['mode'].upper()} costs {expected['score']}"),
                    verification_scope='Registered deterministic dispatch rule, exact prefix replay')
                raise StopReplay
            ride=actual['ride']
            train=actual.get('train') or {}
            if ((train.get('entry'),train.get('exit'))!=(expected['entry'],expected['exit'])
                    or ride['vehicle']!=expected['assigned']
                    or ride['request']['origin']!=expected['selected_ride_origin']
                    or ride['request']['destination']!=expected['selected_ride_destination']
                    or ride['leg'] in self.jobs_by_leg):
                raise StopReplay
            self.jobs_by_leg[ride['leg']]=evt['id']
            route=[(self.jobs_by_leg[leg],{'pickup':'p','dropoff':'d'}[action])
                   for _,action,leg,_ in ride['route']]
            if route!=expected['actual_inserted_route']:
                raise StopReplay

    network=LineNetwork(d)
    for sign in (1,-1):
        trace=branches[sign,0]
        if trace.get('movements')!=[]:
            continue
        replay=Prefix(d,sign,0)
        replay.witness=None
        replay.jobs_by_leg={}
        try:
            replay.run()
        except (KeyError,TypeError,ValueError,IndexError,ZeroDivisionError,StopReplay):
            pass
        if replay.witness:
            return replay.witness
    return incomplete('A compact event list is insufficient to verify all four relocation and dispatch histories')


def check(pid,instance,solution,scratch):
    if not __debug__:
        return dict(passed=None,category='check_error',reason='Verification requires Python assertions')
    raw=instance.read_bytes()
    data=json.loads(raw)
    submitted=json.loads(solution.read_bytes())
    digest=hashlib.sha256(raw).hexdigest()
    # Older completed forms use the solution label. Only accept that
    # alias for an unambiguous, fully bound decision envelope.
    if submitted.get('schema_version')=='benchmark.solution.v1':
        if set(submitted)!={'schema_version','problem_id','instance_sha256','decisions'}:
            return dict(passed=False,reason='Unexpected solution envelope fields')
        submitted=dict(submitted,schema_version='benchmark.template.v1')
    if submitted.get('schema_version')=='benchmark.template.v1':
        if submitted.get('instance_sha256')!=digest or submitted.get('problem_id')!=pid or not isinstance(submitted.get('decisions'),dict):
            return dict(passed=False,reason='Invalid identity or decisions')
        submitted=submitted['decisions']
    if submitted.get('instance_sha256',digest)!=digest or submitted.get('input_sha256',digest)!=digest:
        return dict(passed=False,reason='Wrong instance')
    submitted.pop('instance_sha256',None)
    if 'objective_value' in submitted and 'objective' in submitted and submitted['objective_value']!=submitted['objective']:
        return dict(passed=False,reason='Conflicting objective fields')
    metadata={'instance_id','input_sha256','objective','objective_value','status','sense','problem_id','lower_bound','upper_bound','objective_interval'}
    if not any(k not in metadata and v is not None and v!=[] and v!={} and v!='' for k,v in submitted.items()):
        return dict(passed=False,category='format_error',reason='Supply nonempty decision variables')
    case=(data.get('metadata') or {}).get('instance_id',data.get('instance_id',data.get('case',data.get('id'))))
    if submitted.get("instance_id",case)!=case:
        return dict(passed=False,reason="Wrong case identifier")
    from shutil import copytree
    target=scratch/'archive'
    def ignore(parent,names):
        return [n for n in names if n.startswith('.') or n=='__pycache__' or (not n.endswith('.py') and not (Path(parent)/n).is_dir())]
    copytree(SOLVER/'source',target,ignore=ignore)
    if (HERE/'archive').is_dir():
        copytree(HERE/'archive',target,dirs_exist_ok=True)
    sys.path.insert(0,str(target))
    import publication_check
    if isinstance(submitted.get('trajectories'),list):
        return _compact_counterexample(data,submitted['trajectories'])
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_03'
        submitted['status']='completed_source_incremental_dispatch_policy'
        if 'objective_value' in submitted: submitted.setdefault('objective', submitted['objective_value'])
        submitted.pop('objective_value',None)
        paths=submitted['trajectories']
        if set(paths)!={f'sign{k}_w{w}' for k in (1,-1) for w in (0,1)}:
            return dict(passed=False,reason='Missing dispatch branch')
        verified={}
        costs={}
        d=publication_check.supply_roots(data)
        for sign in (1,-1):
            for w in (0,1):
                name=f'sign{sign}_w{w}'
                row=publication_check.decode_trace(paths[name])
                if row['sign']!=sign or row['W_min']!=w:
                    return dict(passed=False,reason='Wrong branch in this trace')
                v=publication_check.verify(d,row)
                verified[name]=dict(complete=v['completed'],served=row['served_original'],ordinary=row['scheduled_original'],
                          physical_rides=v['rides_checked'],trains=len(row['train_segments']),
                          relocation_calls=len(row['relocations']),last_arrival=row['maximum_completion_time'],halt=row['halt'])
                costs[name]=[decision.get('objective') for decision in v['verified_relocations']]
        return dict(passed=(costs==submitted['objective'] and submitted.get('sources',verified)==verified),
                    scope='Full dispatch and relocation histories',verified_components=costs)
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res

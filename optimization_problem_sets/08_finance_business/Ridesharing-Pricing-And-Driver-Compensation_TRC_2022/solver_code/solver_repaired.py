import json,pathlib,argparse,time,math

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_model_constraints',_ValidationPath(__file__).with_name('model_constraints.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

def solve(data):
    if data.get('shared_premium_reserve',{}).get('accounting')=='individual-premium-trip-v2':
        from rideshare_continuation import solve_market_continuations
        return solve_market_continuations(data)
    if data.get('model_variant')=='coupled_extension' and 'shared_premium_reserve' in data:
        from rideshare_budget import solve_market
        return solve_market(data)
    deadline=time.monotonic()+3600
    _validation.validate_input(data['model_data'])
    start=time.time();d=data['model_data'];states=d['states'];tab=d['transition_reward'];gamma=d['gamma'];V={'terminal':0.};policy={};residual=0.;prob_error=0.
    assert 0<=gamma<=1 and abs(sum(d['initial_distribution'].values())-1)<1e-10
    for s in sorted(states,key=lambda x:-x['time']):
        if time.monotonic()>deadline:raise TimeoutError('3600 second instance limit')
        sid=s['id']
        if sid=='terminal':continue
        values=[]
        for row in tab[sid]:
            prob_error=max(prob_error,abs(sum(v['probability'] for v in row['next'])-1))
            assert all(v['probability']>=0 for v in row['next'])
            values.append(row['reward']+gamma*sum(v['probability']*V[v['state']] for v in row['next']))
        policy[sid]=max(range(len(values)),key=values.__getitem__);V[sid]=values[policy[sid]]
    objective=sum(p*V[s] for s,p in d['initial_distribution'].items());dist=dict(d['initial_distribution']);forward=0.;served=[0.,0.,0.]
    for t in range(d['horizon_hours']):
        nd={}
        for s,p in dist.items():
            row=tab[s][policy[s]];forward+=gamma**t*p*row['reward']
            for i,q in enumerate(row['expected_served']):served[i]+=p*q
            for n in row['next']:nd[n['state']]=nd.get(n['state'],0)+p*n['probability']
        dist=nd
    for sid in policy:
        for row in tab[sid]:
            q=row['reward']+gamma*sum(n['probability']*V[n['state']] for n in row['next']);residual=max(residual,q-V[sid])
    validation=_validation.check_solution(d,policy,V,objective,deadline)
    return {'status':'optimal' if validation['passed'] else 'validation_failed','objective_value':objective,'best_bound':objective,'mip_gap':0,'runtime_seconds':time.time()-start,'policy_action_index':policy,'value_function':V,'expected_served_by_grid':served,'validation':validation,'optimality_scope':'Exact optimum of supplied finite MDP with clock included in state.'}
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--instance',required=True);a.add_argument('--output',required=True);a.add_argument('--time-limit',type=float,default=3600);o=a.parse_args();r=solve(json.loads(pathlib.Path(o.instance).read_text('utf-8-sig')));pathlib.Path(o.output).write_text(json.dumps(r,ensure_ascii=False,indent=2,allow_nan=False),encoding='utf-8')

"""Independent finite MDP policy/domain/Bellman verification for current P0115 TeX."""
import math,itertools,time

def validate_input(d):
    states={s['id']:s for s in d['states']}; H=d['horizon_hours'];actions=d['actions'];tab=d['transition_reward'];mu=d['initial_distribution']
    assert H==12 and len(states)==109 and len(states)==len(d['states']) and states['terminal']['time']==H
    assert abs(d['gamma']-.97)<1e-12
    expected=set(itertools.product([2.4,2.8,3.3],repeat=3))
    prices_wages={(tuple(a['price_per_km']),tuple(a['wage_per_km'])) for a in actions}
    assert prices_wages==set(itertools.product(expected,itertools.product([1.3,1.65],repeat=3))) and len(actions)==216
    assert set(mu)=={s for s,x in states.items() if x['time']==0}
    assert all(math.isfinite(p) and p>=0 for p in mu.values()) and abs(sum(mu.values())-1)<=1e-10
    assert set(tab)==set(states)-{'terminal'}
    for sid,rows in tab.items():
        assert len(rows)==len(actions)
        for row in rows:
            assert math.isfinite(row['reward']) and row['next']
            assert all(n['state'] in states and math.isfinite(n['probability']) and n['probability']>=0 for n in row['next'])
            assert abs(sum(n['probability'] for n in row['next'])-1)<=1e-10
            assert all(states[n['state']]['time']==states[sid]['time']+1 for n in row['next'])
            if states[sid]['time']==H-1:assert all(n['state']=='terminal' for n in row['next'])
    return states

def check_solution(d,policy,V,objective,deadline=float('inf'),*,require_optimality=True):
    """Verify a policy; solver certificates additionally require optimality.

    The TeX policy constraints use V^pi and its own Bellman equalities.
    Alternative-action inequalities certify V*, not feasibility of V^pi.
    """
    states=validate_input(d);tab=d['transition_reward'];gamma=d['gamma'];tol=1e-7;errors=[];residual=0.;count=0;optimality_residual=0.
    def check(ok,label):
        nonlocal count
        count+=1
        if not ok:errors.append(label)
    check(set(policy)==set(tab),'policy defined at every nonterminal state')
    check(set(V)==set(states),'value function defined for every state')
    check(all(math.isfinite(x) for x in V.values()) and math.isfinite(objective),'finite candidate')
    check(abs(V.get('terminal',float('inf')))<=tol,'terminal value zero')
    if errors:return {'passed':False,'errors':errors,'checked':count}
    for sid,rows in tab.items():
        if time.monotonic()>deadline:raise TimeoutError('3600 second instance limit')
        a=policy[sid];valid=isinstance(a,int) and not isinstance(a,bool) and 0<=a<len(rows)
        check(valid,'policy simplex/action domain '+sid)
        if not valid:
            # A violated action domain is already a mathematical rejection.
            # Do not index the transition table with that invalid action below.
            return {'passed':False,'errors':errors,'checked':count}
        qs=[r['reward']+gamma*sum(n['probability']*V[n['state']] for n in r['next']) for r in rows]
        err=abs(V[sid]-qs[a]);residual=max(residual,err);check(err<=tol,'Bellman equality '+sid)
        for q in qs:
            optimality_residual=max(optimality_residual,q-V[sid])
            if require_optimality:check(q<=V[sid]+tol,'Bellman optimality inequality '+sid)
    dist=dict(d['initial_distribution']);forward=0.
    for t in range(d['horizon_hours']):
        nd={}
        for sid,prob in dist.items():
            row=tab[sid][policy[sid]];forward+=gamma**t*prob*row['reward']
            for n in row['next']:nd[n['state']]=nd.get(n['state'],0.)+prob*n['probability']
        dist=nd
        check(all(p>=-tol for p in dist.values()) and abs(sum(dist.values())-1)<=tol,'forward probability conservation')
    check(set(dist)=={'terminal'} and abs(dist.get('terminal',0)-1)<=tol,'terminal probability one')
    expected=sum(p*V[s] for s,p in d['initial_distribution'].items())
    check(abs(expected-objective)<=tol and abs(forward-objective)<=tol,'initial value and forward objective')
    return {'passed':not errors,'errors':errors[:40],'checked':count,'max_Bellman_equality_residual':residual,'objective_forward_evaluation':forward,'terminal_probability':dist.get('terminal',0),
            'optimality_required':require_optimality,'optimality_checked':True,
            'optimality_passed':not errors and optimality_residual<=tol,
            'max_Bellman_optimality_violation':optimality_residual,
            'scope':'all current TeX policy domains, Bellman equalities, terminal condition and initial objective; '+('optimality inequalities required' if require_optimality else 'optimality reported separately')}

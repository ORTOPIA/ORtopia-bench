"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
from pathlib import Path
import json, sys, hashlib
HERE=Path(__file__).resolve().parent
SOLVER=HERE.parent/'solver_code'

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
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_01'
        if small: submitted['status']='globally_optimal_exact_implicit'
        if not small: submitted['status']='globally_optimal_free_endpoint_menu'
        if 'objective_value' in submitted: submitted.setdefault('objective', submitted['objective_value'])
        submitted.pop('objective_value',None)
        import check_feasibility as v
        if not small:
            return publication_check.verify_free_endpoint_menu(data,submitted)
        par=v.read_json(instance)['parameters']
        m,s,e=(v.I(par[key]) for key in ('mu_theta','sigma_theta','sigma_epsilon'))
        k,r=v.I(par['information_cost']['k']),v.I(par['operations_costs']['rho'])
        symbols=dict(submitted['actions'])
        co=symbols.pop('coefficient_enclosures')
        if symbols!=v.HINGE:
            return dict(passed=False,reason='Incorrect truthful menu or response rule')
        t=v.precision(s,e,k,r)
        v.need(0<t.lo<=t.hi<1,'No interior precision')
        d,demand,L,a,bterm=v.quantities(t,s,e,k,r)
        lam=L/v.overlap(bterm/a,v.I(v.HALF,v.ONE))
        prob,mean,second,moment=v.integrals(lam)
        v.zero_check(moment-L,'relaxation moment')
        v.zero_check(a-bterm/prob,'outer derivative')
        slope=lam/d
        threshold=m-1/slope
        delta=m-threshold
        gamma=k*(1/t-1)
        offset=gamma-second/(2*slope)
        v.need(slope.lo>0 and delta.lo>0,'Nonconvex utility')
        v.keys(co,('t','lambda','b','h','K'),'menu enclosure')
        bounds=v.Claims()
        for key,value in [('t',t),('lambda',lam),('b',slope),('h',threshold),('K',offset)]:
            bounds.box(key,co[key],value)
        net=v.fixed_net(t,delta,slope,offset,s,k)
        v.zero_check(net,'ex ante participation')
        v.zero_check(k/t**2-slope*s**2*t*v.normal(delta/d)[0],'fixed-menu derivative')
        # A nondecreasing commission gives global truthfulness and positive
        # delta bounds the acquisition payoff curvature above by -2k.
        for w in (t/2,(t+1)/2,v.I(1)):
            loss=net-v.fixed_net(w,delta,slope,offset,s,k)
            v.need((loss-k*(w-t)**2).lo>=0,'Fixed-menu acquisition deviation')
        payoff=m+mean-net-gamma-second/2-r*demand
        dual=m+second/2-lam*L-gamma-r*demand
        v.zero_check(dual-payoff,'primal and dual')
        bounds.box('objective',submitted['objective']['global_value_enclosure'],v.I(payoff.lo,dual.hi))
        return dict(passed=True,scope='Truthful menu, acquisition, participation and producer payoff')
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res

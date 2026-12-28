"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
from pathlib import Path
import json, sys, hashlib
from fractions import Fraction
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
        submitted['status']='optimal_certified'
        import verify_solution as v
        if not small:
            publication_check.check_sku(data,submitted)
        c=data.get('aggregate_projection',data)
        d=c['derived']
        F=Fraction
        a,k,q,H=[F(d[key]) for key in ('alpha_w','kappa_w','sigma_w_squared','w_tilde')]
        K=F(c['K_prime'])
        mt,mu,ct,kap,bar,b=[list(map(F,d[key])) for key in ('m_tilde','mu_tilde','c_tilde','kappa','lambda_bar','b')]
        diag=[F(row[i]) for i,row in enumerate(d['A'])]
        costs=[x*y for x,y in zip(ct,mu)]
        g=costs[-1]
        slope=[a*m/z for m,z in zip(mt,diag)]
        intercept=[s*k-h for s,h in zip(slope,kap)]
        v.need(v.dot(mt,slope)==1 and v.dot(mt,intercept)==0,'Class projection')
        N=F(d['Lambda'])
        n=int(N**0.5)
        v.need(n*n==N,'Demand scaling')
        endpoints=[]
        for u in (-K,K):
            theta=[s*u+x for s,x in zip(slope,intercept)]
            adjusted=[x-n*v1 for x,v1 in zip(bar,theta)]
            v.need(v.dot(mt,theta)==u and max(map(abs,theta))<=F(c['K']) and min(adjusted)>0,'Class constraints')
            endpoints.append(dict(action=u,theta=theta,adjusted_rates=adjusted,relative_abs_adjustments=[abs(n*z)/x for z,x in zip(theta,bar)]))
        v.fields(submitted['class_reconstruction'],dict(theta_slope=slope,theta_intercept=intercept,action_endpoint_checks=endpoints,
                K=c['K'],K_prime=K,raw_cost_order=[F(x)*F(y) for x,y in zip(c['c'],c['mu'])],scaled_cost_order=costs,
                raw_parent_minus_workload_cost=-v.dot(diag,[x*x for x in kap]),Z_per_W=[z/H for z in b],D_per_U=[0]*(len(mt)-1)+[mu[-1]]),'class reconstruction')
        model=v.Hamiltonian(a,k,K,q/2,g)
        end=-k*q/(q+k*H)
        beta=a*k*k
        v.need(k<0 and end<=K and model.u(g)==end and 2*a*(end+k)==g and model.integral(beta,g,1,100)==(H,H),'Rational reflected boundary')
        v.fields(submitted['reference_branch'],dict(branch='rational',psi='-k*q/(q+k*w)',action_at_0=-k,action_at_H=end,
                 beta_exact=beta,invariant_density_proportional_to='(1+k*w/q)^2'),'rational feedback')
        fb=submitted['feedback']
        v.fields(fb,dict(definition='At w invert w=D*integral_0^y ds/(beta-F(s)), then take psi(w)=clip(y/(2*a)-k,-K_prime,K_prime). F(s)=a*(u(s)+k)^2-s*u(s).',
                 boundary_slopes=[0,g],action_range=[model.u(F(0)),model.u(g)],
                 upper_bound_binds_on_positive_length=model.switches[1]<g,strict_action_margin=K-max(abs(model.u(F(0))),abs(model.u(g)))),'feedback law')
        ys=sorted({g*j/8 for j in range(9)}|{y for y in model.switches if 0<y<g})
        for row,y in zip(fb['policy_samples'],ys,strict=True):
            u=model.u(y)
            v.fields(row,dict(V_prime=y,optimal_action=u,theta=[s*u+z for s,z in zip(slope,intercept)]),'feedback table')
            w=q*y/(2*a*k*k-k*y)
            lo,hi=map(F,row['workload_interval'])
            v.need(0<=lo<=w<=hi<=H and u==-k*q/(q+k*w),'Incorrect workload interval')
        return dict(passed=F(str(submitted['objective_value']))==beta,scope='Projection, class reconstruction, feedback and exact workload cost', objective_exact=str(beta), objective=float(beta))
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res, dict) and res.get("passed") is True:
        for check in res.get("checks", ()):
            if isinstance(check, dict) and "objective_bounds" in check:
                lo, hi = map(Fraction, check["objective_bounds"])
                if lo == hi:
                    res.update(objective_exact=str(lo), objective=float(lo))
                else:
                    res.update(verified_objective_interval=[str(lo), str(hi)])
                break
    if isinstance(res,bool):
        return {'passed':res}
    return res

"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
from fractions import Fraction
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
    if data.get("alpha")==0 and ("actions" in submitted and "certificate" in submitted):
        a=submitted["actions"];cert=submitted["certificate"]
        if ((isinstance(a,dict) and a.get("type")=="periodic" and a.get("prefix")==[])
                or (isinstance(a,list) and cert.get("type")=="periodic")):
            def q(t):
                if type(t) not in (str,int,float):
                    raise ValueError("Non-numeric price")
                return Fraction(str(t))
            if isinstance(a,list):
                if (cert['start_t']!=0 or len(a)!=data["explicit_periods"] or
                        cert['period']!=len(cert['prices']) or len(cert['exact_prices'])!=cert['period']):
                    raise ValueError("Inconsistent trajectory dimensions")
                cycle=list(map(q,cert['exact_prices']))
                if not cycle or [float(x) for x in cycle]!=cert['prices']:
                    raise ValueError("Conflicting exact and numeric prices")
                for t,row in enumerate(a):
                    previous=cycle[(t-1)%len(cycle)] if t else q(data['r_0'])
                    if (row["t"]!=t or row["price"]!=float(cycle[t%len(cycle)]) or
                            row["reference_price"]!=float(previous)):
                        raise ValueError(f"Periodic policy and trajectory differ at t={t}")
            else:
                cycle=list(map(q,a["cycle"]))
            if not cycle or len(cycle)>10000:raise ValueError("Unsupported price cycle")
            upper=q(data['U']);gamma=q(data['gamma'])
            if not 0<gamma<1:raise ValueError("Invalid discount rate")
            if any(not 0<=price<=upper for price in cycle):
                return dict(passed=False,feasibility_passed=False,reason="Price outside [0,U]")
            # With alpha=0 the state is exactly the previous price. At
            # most one transient stage precedes the repeating reward cycle.
            def payoff(state,p):
                eta=q(data['eta_plus' if state>p else 'eta_minus'])
                return p*(q(data["b"])-q(data["a"])*p+eta*(state-p))
            tail=cycle[1:]+cycle[:1]
            block=sum(gamma**i*payoff(state,p) for i,(state,p) in enumerate(zip(cycle,tail)))
            value=payoff(q(data['r_0']),cycle[0])+gamma*block/(1-gamma**len(cycle))
            valid=(float(value)==submitted.get('value') and
                   ('exact_value' not in cert or q(cert['exact_value'])==value))
            return dict(passed=valid,feasibility_passed=True,objective_verified=valid,optimality_checked=False,
                        objective_recomputed=float(value),objective_exact=str(value),
                        verification_scope="All price and reference states, periodic infinite discounted payoff")
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_01'
        submitted['status']='optimal'
        submitted['value']=submitted.pop('objective_value')
        import check_feasibility as v
        d=v.load_json(instance)
        v.validate_input(d,v.identity(d),[])
        a,b,h,g=[d[key] for key in ('a','b','alpha','gamma')]
        unit=b/a
        u=d['U']/unit
        t=1-h
        e=[d['eta_minus']/a,d['eta_plus']/a]
        actions=submitted['actions']
        v.fixed(actions,dict(kind='stationary_feedback',select='loss if W_loss(x)>=W_gain(x), gain otherwise',
                              formula='p=price_unit*(intercept+slope*x), x=r/price_unit'),'feedback rule')
        v.keys(actions['rules'],('loss','gain'),'rules')
        rules=[]
        for label in ('loss','gain'):
            rule=actions['rules'][label]
            p,r=v.rational(rule['intercept']),v.rational(rule['slope'])
            v.need(0<=p<=u and 0<=p+r*u<=u,'Infeasible affine rule')
            rules.append((p,r))
        # For each affine rule, the attaining continuation is the other
        # value piece. Solve the two coupled coefficient equations at each degree.
        A=[t*p for p,r in rules]
        B=[h+t*r for p,r in rules]
        def pair(rhs,m):
            det=1-m[0]*m[1]
            return [(rhs[i]+m[i]*rhs[1-i])/det for i in (0,1)]
        z=pair([r*(e[i]-(1+e[i])*r) for i,(p,r) in enumerate(rules)],[g*q*q for q in B])
        y=pair([r+e[i]*p-2*(1+e[i])*p*r+2*g*z[1-i]*A[i]*B[i] for i,(p,r) in enumerate(rules)],[g*q for q in B])
        c=pair([p-(1+e[i])*p*p+g*A[i]*(y[1-i]+z[1-i]*A[i]) for i,(p,r) in enumerate(rules)],[g,g])
        for i in (0,1):
            for j in (0,1):
                coeff=(c[i]-g*c[j],y[i]-g*h*y[j],z[i]-g*h*h*z[j],-1-g*t*y[j],-e[i]-2*g*h*t*z[j],1+e[i]-g*t*t*z[j])
                v.need(v.rectangle_minimum(coeff,u)>=0,'Negative Bellman slack')
        pieces=list(zip(c,y,z))
        def values(x):return [b*unit*v.polynomial(piece,x/unit) for piece in pieces]
        state=d['r_0']
        first=values(state)
        p,r=rules[int(first[0]<first[1])]
        price=p*unit+r*state
        next_state=h*state+t*price
        eta=d['eta_plus' if state>price else 'eta_minus']
        payoff=price*(b-a*price+eta*(state-price))
        v.need(payoff+g*max(values(next_state))==max(first),'Bellman equality')
        return dict(passed=(price==v.rational(actions['first_price']) and max(first)==v.rational(submitted['value'])),
                    scope='Both affine prices and all continuous Bellman inequalities', objective_exact=str(max(first)), objective=float(max(first)))
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res, dict) and res.get("passed") is True:
        for check in res.get("checks", ()):
            if isinstance(check, dict) and check.get("check") == "initial policy and objective":
                output = check["verified_outputs"]
                # The bounds-only verifier prices the constant sequence
                # directly and reports that return as the lower endpoint.
                value = output["value"] if "value" in output else output["lower_bound"]
                if isinstance(value, list):
                    # A + B*sqrt(D) in the exact Bellman certificate.
                    from math import isqrt
                    radicand = Fraction(next(row["radicand"] for row in res["checks"]
                                              if isinstance(row, dict) and "radicand" in row))
                    a, b = map(Fraction, value)
                    scale = 1 << 128
                    low = isqrt(int(radicand * scale**2))
                    pair = sorted(a + b*Fraction(tick, scale) for tick in (low, low + 1))
                    res["verified_objective_interval"] = list(map(str, pair))
                else:
                    res.update(objective_exact=str(value), objective=float(Fraction(value)))
                break
    if isinstance(res,bool):
        return {'passed':res}
    return res

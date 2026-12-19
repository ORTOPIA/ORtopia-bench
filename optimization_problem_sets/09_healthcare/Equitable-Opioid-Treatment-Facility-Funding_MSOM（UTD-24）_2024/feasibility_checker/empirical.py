"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'I011') != 'I011':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (FileNotFoundError) as exc:
        return {"passed": None, "category": "missing_artifact", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


from fractions import Fraction as F
def evaluate(d, sol):
    S=d['state_parameters'];COUNTIES=S['counties'];C=len(COUNTIES);T=S['quarters'];N=S['facility_target'];B=F(S['quarterly_budget']);delta=F(S['delta']);unit=S['budget_unit'];scale=S['state_scale'];w=S['weights'];state_names=('S','P','I','A','R','D')
    rates={k:F(v) for k,v in {**S['state_fixed_rates'],**d['calibration']}.items()}
    initial=list(map(F,S['base_state_counts']))
    n=[v[2] for v in COUNTIES];minimum=[max(1,q) for q in n]
    lower=[F(S['min_per_facility']*q) for q in minimum]
    upper=[F(S['upper_per_facility']*(q+S['additional_target'])) for q in n]
    fips=[v[0] for v in COUNTIES];totalpop=sum(v[3] for v in COUNTIES)
    fac_cost=[F(w['prescribing'])/F(v[4])+F(w['SVI'])/F(v[5]) for v in COUNTIES]
    bud_cost=[F(w['population'])*totalpop/(v[3]*unit) for v in COUNTIES]
    dmin=F(S['min_per_facility']);cost=F(S['cost_per_patient'])
    def fields(k):
        return [f'{v}_{k}' for v in state_names]
    def ukey(f,i,k):return f'{f}_{i}_{k}'
    def declarations():
        yield 'h','continuous',0,None
        for k in range(T):
            for v in fields(k):yield v,'continuous',0,None
        for i in range(C):
            yield f'x_{i}','integer',1,N
            yield f'z_{i}','continuous',F(1,N),1
            for k in range(T):
                yield ukey('b',i,k),'continuous',0,None
                yield ukey('r',i,k),'continuous',0,None
            for j in range(1,N+1):
                yield ukey('p',i,j),'binary',0,1
                yield ukey('o',i,j),'continuous',0,1
    def rows():
        yield '27',{**{f'x_{i}':1 for i in range(C)},'h':-1},'<=',N
        for k in range(T):
            yield '28c_'+str(k),{ukey('b',i,k):1 for i in range(C)},'<=',B
        for i in range(C):
            x,z=f'x_{i}',f'z_{i}';lo,up=lower[i],upper[i]
            yield '28a_'+str(i),{x:1},'>=',n[i]
            yield '29a1_'+str(i),{x:1,**{ukey('p',i,j):-j for j in range(1,N+1)}},'=',0
            yield '29a2_'+str(i),{ukey('p',i,j):1 for j in range(1,N+1)},'<=',1
            yield '29a3_'+str(i),{ukey('o',i,j):j for j in range(1,N+1)},'=',1
            for j in range(1,N+1):
                p,o=ukey('p',i,j),ukey('o',i,j)
                yield ukey('29b',i,j),{o:1,p:-F(1,N)},'>=',0
                yield ukey('29c',i,j),{o:1,p:-1,z:-1},'>=',-1
                yield ukey('29d',i,j),{o:1,p:-1},'<=',0
                yield ukey('29e',i,j),{o:1,p:-F(1,N),z:-1},'<=',-F(1,N)
            for k in range(T):
                b,r=ukey('b',i,k),ukey('r',i,k)
                yield ukey('28d',i,k),{r:1},'>=',dmin
                if k:yield ukey('28e',i,k),{ukey('b',i,k-1):1,b:-1},'<=',10000
                yield ukey('28fL',i,k),{b:1},'>=',lo
                yield ukey('28fU',i,k),{b:1},'<=',up
                yield ukey('29f',i,k),{r:1,z:-lo,b:-F(1,N)},'>=',-lo/N
                yield ukey('29g',i,k),{r:1,z:-up,b:-1},'>=',-up
                yield ukey('29h',i,k),{r:1,z:-up,b:-F(1,N)},'<=',-up/N
                yield ukey('29i',i,k),{r:1,z:-lo,b:-1},'<=',-lo
        for j,v in enumerate(fields(0)):yield 'initial_'+v,{v:1},'=',initial[j]
        e,g,be,al,ph,ze,mu,de,si=[rates[z] for z in ('epsilon','gamma','beta','alpha','phi','zeta','mu','delta','sigma')]
        for k in range(T-1):
            s,p,i,a,r,dead=fields(k);ns,np,ni,na,nr,nd=fields(k+1)
            yield f'28g_{k}',{ns:1,s:-1+delta*al,p:-delta*e,r:-delta*de},'=',0
            yield f'28h_{k}',{np:1,p:-1+delta*(e+g+be),s:-delta*al},'=',0
            yield f'28i_{k}',{ni:1,i:-1+delta*ph,p:-delta*be},'=',0
            ctl={ukey('b',j,k):delta/cost for j in range(C)}
            ctl.update({ukey('r',j,k):-delta*n[j]/cost for j in range(C) if n[j]})
            yield f'28j_{k}',{na:1,a:-1+delta*(ze+mu),p:-delta*g,r:-delta*si,i:-delta*ph,**ctl},'=',0
            yield f'28k_{k}',{nr:1,r:-1+delta*(de+si),a:-delta*ze,**{v:-coef for v,coef in ctl.items()}},'=',0
            yield f'28l_{k}',{nd:1,dead:-1,a:-delta*mu},'=',0
    def objcoef():
        terms={f'D_{T-1}':F(w['death'],scale),'h':F(w['over_target'])}
        terms.update({f'A_{k}':F(w['oud'],scale) for k in range(T)})
        terms.update({f'x_{i}':fac_cost[i] for i in range(C)})
        terms.update({ukey('b',i,k):bud_cost[i] for i in range(C) for k in range(T)})
        return terms
    def assignment(sol):
        for name,value in [('h',sol['over_target']),*[(f'{j}_{k}',s) for k,row in enumerate(sol['states']) for j,s in zip(state_names,row)]]:yield name,F(value)
        for i,(x,bud,rr) in enumerate(zip(sol['facilities'],sol['budget_dollars'],sol['product_aux_dollars'])):
            yield f'x_{i}',F(x);yield f'z_{i}',F(1,x)
            for k in range(T):
                yield ukey('b',i,k),F(bud[k]);yield ukey('r',i,k),F(rr[k])
            for j in range(1,N+1):
                yield ukey('p',i,j),int(j==x);yield ukey('o',i,j),F(1,x) if j==x else 0
    for name in ("facilities","budget_dollars","product_aux_dollars"):
        assert len(sol[name])==C
    for name in ("budget_dollars","product_aux_dollars"):
        assert all(len(row)==T for row in sol[name])
    assert all(type(f) is int and 1<=f<=N for f in sol["facilities"])
    assert len(sol["states"])==T and all(len(row)==6 for row in sol["states"])
    v=dict(assignment(sol))
    assert len(v)==d["variables"]
    for key,kind,lo,hi in declarations():
        x=v[key]
        assert lo<=x and (hi is None or x<=hi),key
        if kind in ("binary","integer"):
            assert int(x)==x
    nrows=0
    for name,coeff,rel,rhs in rows():
        value=sum(c*v[j] for j,c in coeff.items())
        assert {"<=":value<=rhs,">=":value>=rhs,"=":value==rhs}[rel], name
        nrows+=1
    assert nrows==d["explicit_linear_rows"]
    return sum(c*v[j] for j,c in objcoef().items())

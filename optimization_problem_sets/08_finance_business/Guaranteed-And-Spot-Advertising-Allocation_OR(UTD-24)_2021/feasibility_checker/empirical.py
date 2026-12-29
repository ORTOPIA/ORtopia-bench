"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'criteo_ad_delivery') != 'criteo_ad_delivery':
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


from fractions import Fraction
S=10**6

def reach_bounds(n,k):
    # Enclose (1-1/n)^k using integer interval arithmetic at 36 decimal places.
    precision=10**36
    x=(n-1)*precision//n
    y=-(-(n-1)*precision//n)
    low=high=precision
    while k:
        if k&1:
            low=low*x//precision
            high=(high*y+precision-1)//precision
        x=x*x//precision
        y=(y*y+precision-1)//precision
        k//=2
    return n*(precision-high)*S//precision,(n*(precision-low)*S+precision-1)//precision

def gamma(size):
    return min(size, math.isqrt(3*size-1)+1)

def parameters(d):
    J={c:[] for c,*_ in d['guaranteed']}
    W={c:[] for c,_ in d['spot']}
    D={c:t for c,t,*_ in d['guaranteed']}
    R={c:r for c,_,r,*_ in d['guaranteed']}
    B=dict(d['spot'])
    E=[]
    for i,(v,c,rate) in enumerate(d['pairs']):
        n,low,high=d['segments'][v]
        l0,l1=reach_bounds(n,low)
        h0,h1=reach_bounds(n,high)
        E.append((v,c,low,high,rate,(l0,l1,(l0+h0)//2,(l1+h1+1)//2)))
        (J if c in J else W)[c].append(i)
    if 'risk_envelope' in d:
        assert d['risk_envelope']=='symmetric_week_support'
        assert d['page_slots']==1 and d['knots']==[0,1]
        assert set(J).isdisjoint(W) and all(len(seg)==3 and seg[0]>1 and 0<seg[1]<seg[2] for seg in d['segments'])
        assert all((c in W and type(rate)==int and rate>=0 and rate%2==0)or(c in J and rate==None)for v,c,rate in d['pairs'])
        assert type(d['gamma_revenue'])==int and 1<=d['gamma_revenue']<=len(d['segments'])
        assert all(type(gd)==type(gr)==int and 1<=gd<=len(J[c]) and 1<=gr<=len(J[c]) for c,_,_,gd,gr in d['guaranteed'])
    else:
        assert gamma(len(d['segments']))==d['gamma_revenue']
        assert all(gamma(len(J[c]))==gd==gr for c,_,_,gd,gr in d['guaranteed'])
    return d['segments'], E, J, W, D, R, B

def native(d):
    segments,E,J,W,D,R,B=parameters(d)
    obj=[]; box=[]; names=[]
    def col(name,upper,cost=0):
        idx=len(box);box.append(max(0,int(upper)));obj.append(cost);names.append(name);return idx
    def upper(k):return (k+S-1)//S
    V=len(segments)
    byv=[[] for _ in range(V)]
    for i,z in enumerate(E):byv[z[0]].append(i)
    p=[col(('p',i),1) for i in range(len(E))]
    m={i:col(('m',i),upper(E[i][4]*(E[i][3]-E[i][2])//2)) for c in W for i in W[c]}
    x=col(('x',),max(sum(box[m[i]] for i in es if i in m) for es in byv),-d['gamma_revenue'])
    h={c:col(('h',c),upper(B[c]),1) for c in W}
    md={i:col(('md',i),(E[i][3]-E[i][2]+1)//2) for c in J for i in J[c]}
    mr={i:col(('mr',i),upper(E[i][5][3])) for c in J for i in J[c]}
    hd={c:col(('hd',c),max(box[md[i]] for i in J[c])) for c in J}
    hr={c:col(('hr',c),max(box[mr[i]] for i in J[c])) for c in J}
    gdgr={c:(a,b)for c,_,_,a,b in d['guaranteed']}
    def rows():
        for es in byv:yield 11,0,[(x,-S)]+[(m[i],S) for i in es if i in m]
        for c,es in W.items():
            yield 12,0,[(h[c],S)]+[(m[i],-S) for i in es]+[(p[i],-E[i][2]*E[i][4]) for i in es]
            for i in es:yield 13,0,[(m[i],S),(p[i],-E[i][4]*(E[i][3]-E[i][2])//2)]
            yield 14,B[c],[(h[c],S)]
        for c,es in J.items():
            gd,gr=gdgr[c]
            yield 15,-D[c],[(hd[c],gd*S)]+[(md[i],S) for i in es]+[(p[i],-(E[i][2]+E[i][3])*S//2) for i in es]
            for i in es:yield 16,0,[(hd[c],-S),(md[i],-S),(p[i],(E[i][3]-E[i][2])*S//2)]
            yield 17,-R[c],[(hr[c],gr*S)]+[(mr[i],-S) for i in es]
            for i in es:
                lo=E[i][5][0];mean=E[i][5][2+0]
                yield 18,0,[(hr[c],-S),(mr[i],S),(p[i],-lo)]
                yield 19,0,[(mr[i],S),(p[i],-mean)]
        for es in byv:yield 20,S,[(p[i],S) for i in es]
    return names,obj,box,rows

def evaluate(d,s):
    assert d['price_scale']==d['contract_scale']==S
    assert s['variable_order']=='case.native()[0]'
    den=s['scale']
    z=s['scaled_native_values']
    assert type(den) is int and den>0 and isinstance(z,list)
    names,cost,box,rows=native(d)
    assert len(z)==len(names)
    assert all(type(x) is int and 0<=x<=u*den for x,u in zip(z,box))
    for tag,b,a in rows():
        assert sum(z[j]*v for j,v in a)<=b*den, tag
    return Fraction(sum(a*b for a,b in zip(cost,z)),den)

"""Independent primal checks for the registered empirical instance."""
import json
import math

def constant(c, s):
    a,b = c["environment"]["beta_true"]
    p = s["policy"]["constant_price"]
    assert type(p) in (int, float) and c["p_l"] <= p <= c["p_h"], "Price outside interval"
    q = 1/(1+math.exp(-a-b*p))
    T,H,stock = c["T"],c["S"],c["C"]
    value = T*p*sum(min(j,stock)*math.comb(H,j)*q**j*(1-q)**(H-j) for j in range(H+1))
    assert math.isclose(value,s["expected_value"],rel_tol=1e-10), "Expected sales mismatch"
    return value



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}

def seasonal(c,s):
    # Prices require only the previous censored season's sales flag and current stock.
    assert set(s)=={'policy','expected_value'}
    p=s['policy'];assert set(p)=={'type','anchor','adjustment','slope','threshold','posting_limits'}
    assert p['type']=='lagged_sales_and_stock'
    a,b=c['environment']['beta_true']
    T,S,C=c['T'],c['S'],c['C'];anchor=p['anchor'];d=p['adjustment'];k=p['slope'];th=p['threshold']
    assert type(th)==int and 0<th<=C
    pl,ph=p['posting_limits']
    assert c['p_l']<=pl<=anchor<=ph<=c['p_h'] and k>=0 and d>=0
    assert all(type(v) in (float,int) and math.isfinite(v) for v in (pl,ph,anchor,d,k))
    profiles={}
    for mode in [-1,0,1]:
        dist=[0.]*(C+1);dist[C]=1.;income=0.
        for h in range(S):
            nxt=[0.]*(C+1);nxt[0]=dist[0]
            for j in range(1,C+1):
                price=min(ph,max(pl,anchor+mode*d+k*((S-h)/S-j/C)))
                assert c['p_l']<=price<=c['p_h']
                q=1/(1+math.exp(-a-b*price));sold=q*dist[j]
                nxt[j-1]+=sold;nxt[j]+=dist[j]-sold;income+=price*sold
            dist=nxt
            assert math.isclose(sum(dist),1,abs_tol=1e-10)
        profiles[mode]=(income,sum(dist[:C-th+1]),dist[0])
    mix=[0.,1.,0.];revenue=0.;hist=[]
    for t in range(T):
        y,pop,zero=[sum(mix[i]*profiles[i-1][j] for i in range(3)) for j in range(3)]
        revenue+=y;hist.append([y,pop,zero]);mix=[1-pop,0,pop]
    return revenue,hist

def evaluate(c,s):
    if 'constant_price' in s['policy']:
        assert set(s['policy'])=={'constant_price'}
        return constant(c,s)
    y,_=seasonal(c,s)
    assert math.isclose(y,s['expected_value'],rel_tol=1e-10),'Seasonal value'
    return y

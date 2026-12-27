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
    return {"passed": True, "category": "verified", "scope": "empirical decision constraints",
            "optimality_checked": False, "value": score}


from fractions import Fraction as F
from math import ceil
S=10**20
PI=F(3141592653589793238,10**18)
PI_ERROR=F(1,10**18)
def enclosure(case,sol):
    controls=list(map(F,sol['control']))
    n=case['steps'];assert len(controls)==n and all(0<=v<=1 for v in controls)
    # For this model both norm growths fit 1.001, including endpoint uncertainties.
    growth=F(1001,1000)
    errors=[0]
    for t in range(n):errors.append(ceil(growth*errors[-1])+10)
    lows=[];highs=[];N=lambda v:F(v,S)
    for name in ('blue','red'):
        q=[S,0,0,0];series=case['scenarios'][name];states=sol['states'][name]
        assert len(states)==n+1 and states[0]==[[1,0],[0,0],[0,0],[1,0]]
        for k,((d,c),u) in enumerate(zip(series,controls)):
            x=-case['dt_us']*c*u/1000; z=case['dt_us']*(d+case['laser_offset_MHz'])
            xx,zz=round(PI*x*S),round(PI*z*S)
            assert S*((abs(x)+abs(z))*PI_ERROR+abs(PI*x-N(xx))+abs(PI*z-N(zz)))<=3
            assert 1+(PI+PI_ERROR)**2*(x*x+z*z)<=growth**2
            assert sum(a*a for a in q)<=9*S*S
            w,i,j,h=q
            q=[w+round(F(-xx*i-zz*h,S)),i+round(F(xx*w-zz*j,S)),
               j+round(F(zz*i-xx*h,S)),h+round(F(zz*w+xx*j,S))]
            w,i,j,h=q;flat=[w,-h,-j,-i,j,-i,w,h]
            for expected,stored in zip(flat,[v for col in states[k+1] for v in col]):
                assert abs(N(expected)-stored)<=N(errors[k+1])+F(1,10**12)
        val=1-abs(N(q[1]));eps=N(errors[-1])
        lows.append(val-eps);highs.append(val+eps)
        assert abs(val-sol['loss'][name])<=eps+F(1,10**13)
    penalty=sum((1-v)**2 for v in controls);assert abs(penalty-sol['F_L'])<F(1,10**10)
    z=sol['zeta'];rs=sol['r']
    for tag in ('blue','red'):
        assert rs[tag]>=0 and abs(rs[tag]-max(0,sol['loss'][tag]-z))<=F(1,10**14)
    assert abs(sol['F_C']-(z+sum(rs.values())))<=F(1,10**14)
    def obj(xs):return sum(xs)/4+max(xs)/2+case['theta']*penalty
    lo,hi=obj(lows),obj(highs)
    # The archived display uses binary64. The exact guarantee uses lo and hi.
    assert lo-F(1,10**13)<=sol['objective']<=hi+F(1,10**13)
    return lo,hi

def evaluate(case,sol):
    case=json.loads(json.dumps(case),parse_float=F)
    sol=json.loads(json.dumps(sol),parse_float=F)
    if isinstance(sol.get("states"),list):
        names = list(case["scenarios"])
        if names != ["blue","red"] or len(sol["states"]) != 2 or len(sol["control"]) != 1:
            raise ValueError("Unrecognized control or scenario axes")
        def flatten(state):
            if not (len(state)==2 and all(len(row)==2 for row in state)
                    and all(len(z)==2 for row in state for z in row)):
                raise ValueError("Expected two by two complex states")
            return state[0]+state[1]
        def named(vals):
            return dict(zip(names,vals,strict=True))
        if set(sol)!={"states","control","risk_threshold","risk_excess","scenario_losses",
                      "CVaR","SOS1_penalty","objective_value"}:
            raise ValueError("Inconsistent scenario fields")
        sol = dict(control=sol["control"][0],states=named([[flatten(s) for s in history] for history in sol["states"]]),
                   loss=named(sol["scenario_losses"]),zeta=sol["risk_threshold"],r=named(sol["risk_excess"]),
                   F_L=sol["SOS1_penalty"],F_C=sol["CVaR"],objective=sol["objective_value"])
    lo,hi=enclosure(case,sol)
    return (lo+hi)/2

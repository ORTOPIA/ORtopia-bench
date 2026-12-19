"""Independent primal checks for the registered empirical instance."""
import json
import math

from collections import defaultdict


def evaluate(case,sol):
    A = case["parameters"]
    L,W = A["L"],A["W"]
    ws = case["hourly_corner_weights"]
    assert type(sol["x_cells"]) is int and type(sol["y_cells"]) is int
    assert min(sol["x_cells"],sol["y_cells"]) > 0
    def marg(x):
        rates={}
        for k in ['p','d']:
            a,b=[4/(L*W)*sum(row[j]*w for row,w in zip(ws[k],(1-x/L,x/L))) for j in [0,1]]
            rates[k]=(a,(b-a)/W)
        return rates
    def node(x,y):
        l=[];line=[];tail=[]
        for a,b in marg(x).values():
            l.append(a+b*y);line.append(a*W+b*W**2/2);tail.append(a*(W-y)+b*(W**2-y*y)/2)
        return *l,*line,*tail
    def simpson(a,b):return [(a,(b-a)/6),((a+b)/2,4*(b-a)/6),(b,(b-a)/6)]
    K=A['capacity'];V=A['bus_kmh'];vwalk=A['walk_kmh'];ht=A['trunk_headway_hours'];mi=A['min_headway_hours'];ma=A['max_headway_hours']
    ta=A['alight_sec']/3600;tb=A['board_sec']/3600;t0=A['stop_sec']/3600;th=A['value_of_time']
    entries=defaultdict(float);active=0.;nx=sol['x_cells'];ny=sol['y_cells'];assert len(sol['strips'])==nx
    for i,st in enumerate(sol['strips']):
        S,Hp,Hd=st['S'],st['Hp'],st['Hd'];assert S>0 and mi<=Hp<=ma and max(ht,mi)<=Hd<=ma and len(st['B'])==ny
        xa,xb=L*i/nx,L*(i+1)/nx
        for x in [xa,xb]:
            _,_,P,D,_,_=node(x,0);active=max(active,P*S*Hp,D*S*Hd)
        assert active<=K+1e-11
        for j,B in enumerate(st['B']):
            assert B>0
            ya,yb=W*j/ny,W*(j+1)/ny
            for x,wx in simpson(xa,xb):
                for y,wy in simpson(ya,yb):
                    p,q,P,D,r,u=node(x,y);weight=wx*wy
                    trip=p+q; freq=1/Hp+1/Hd
                    terms={'stop_infrastructure':A['cost_stop_hour']/th/(S*B),
                    'vehicle_km':A['cost_bus_km']/th*(W+x)*freq/(S*W),
                    'vehicle_hours':A['cost_bus_hour']/th*((W+x)*freq/(V*S*W)+t0*freq/(S*B)+(ta+tb)*trip),
                    'access':(S+B)*trip/(4*vwalk),
                    'waiting':p*(Hp/2+ta*S*Hp*P/2+A['feeder_to_trunk_walk_hours']+ht/2)+q*(A['trunk_to_feeder_walk_hours']+Hd/2+tb*S*ht*D/2),
                    'in_vehicle':(x+y)/V*trip+t0*(r+u)/B+S*(tb*Hp*p*r+ta*Hd*q*u)}
                    for k,cost in terms.items():entries[k]+=weight*cost
    obj=sum(entries.values())

    assert abs(obj-sol["objective_hours"]) < 1e-9
    return obj


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'III-04') != 'III-04':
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
    return {"passed": True, "category": "verified", "scope": "Strip policies, endpoint loads, headways and integrated objective",
            "optimality_checked": False, "value": score}

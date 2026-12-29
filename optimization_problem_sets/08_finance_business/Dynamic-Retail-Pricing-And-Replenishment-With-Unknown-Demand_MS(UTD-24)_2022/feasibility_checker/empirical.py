"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0465-MarkVend-Analytic-Feedback') != 'P0465-MarkVend-Analytic-Feedback':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        if 'service_panel' in model:
            law=get_panel(model,instance)
            if isinstance(decisions,dict) and 'cycles' in decisions:
                value=pairs(model,decisions,law)[0]
            else:value=evaluate(model,decisions,law)
        else:value=evaluate(model,decisions)
        if value is None:
            return {"passed":None,"feasibility_passed":True,"category":"objective_unavailable","reason":"Verified for every history within public demand bounds. Supply registered input.json via --empirical-dir for expected average cents."}
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints", "feasibility_passed": True, "objective_units": "cents per fortnight",
            "optimality_checked": False, "value": score}


from fractions import Fraction as F
import hashlib, os
from pathlib import Path

def number(v):
    if type(v) not in (int, float, str):
        raise ValueError('Expected a price or stock level')
    z = F(str(v))
    if not math.isfinite(float(z)):
        raise ValueError('Nonfinite scalar')
    return z

def actions(model, d):
    """In each period quote a price and order exactly to the stated level.
    Optional ordered cuts split the previous observed demand into intervals.
    A cut belongs to the interval to its right. All rows are precommitted.
    """
    if set(d) == {'prices', 'order_up_to'}:
        assert type(d['prices']) is list and type(d['order_up_to']) is list
        seq = [{'price': p, 'order_up_to': y} for p, y in zip(d['prices'], d['order_up_to'], strict=True)]
    elif set(d) == {'periods'}:
        seq = d['periods']
    else:
        raise NotImplementedError('Submit prices and order_up_to arrays, or periods with previous_demand_cuts and actions')
    assert type(seq) is list and len(seq) == model['T']
    low, high = map(F, model['demand_bounds'])
    plan = []
    for t, row in enumerate(seq):
        assert type(row) is dict
        if set(row) == {'price', 'order_up_to'}:
            cuts = []
            options = [row]
        else:
            assert t > 0 and set(row) == {'previous_demand_cuts', 'actions'}
            assert type(row['previous_demand_cuts']) is list
            cuts = list(map(number, row['previous_demand_cuts']))
            assert cuts == sorted(set(cuts)) and all((low < c < high for c in cuts))
            options = row['actions']
        assert type(options) is list and len(options) == len(cuts) + 1
        choices = []
        for option in options:
            assert type(option) is dict and set(option) == {'price', 'order_up_to'}
            p = number(option['price'])
            y = number(option['order_up_to'])
            if not 0 <= p <= 1:
                raise ValueError('Price outside [0,1]')
            if not t and y < model['initial']:
                raise ValueError('Initial order-up-to level below available stock')
            choices.append((p, y))
        plan.append(([low] + cuts + [high], choices))
    return plan

def oracle(model):
    root = os.environ.get('ORTOPIA_EMPIRICAL_DIR')
    if not root or not (Path(root) / 'input.json').is_file():
        return None
    raw = (Path(root) / 'input.json').read_bytes()
    if hashlib.sha256(raw).hexdigest() != 'd7709e170d706ee64399b6a0b1b725f9fad5376f933d096c8ae0c247a89f31aa':
        raise NotImplementedError('Registered demand law failed authentication')
    data = json.loads(raw)
    if any((data[k] != v for k, v in model.items())):
        raise NotImplementedError('Demand law and public instance disagree')
    return (F(data['intercept']), F(data['slope']), [tuple(map(F, z)) for z in data['noise']])

def evaluate(model, d, registered_panel=None):
    plan = actions(model, d)
    law = registered_panel if registered_panel is not None else oracle(model)
    if law is None:
        for t in range(1, len(plan)):
            maximum = max((y for _, y in plan[t - 1][1]))
            cuts, row = plan[t]
            for j, (_, y) in enumerate(row):
                if y < maximum - cuts[j]:
                    if y < min((level for _, level in plan[t - 1][1])) - cuts[j + 1]:
                        if len(row) == 1:
                            raise ValueError('Order below carried stock throughout demand support')
                    raise NotImplementedError('Public demand bounds insufficient to certify ordering. Supply registered input.json via --empirical-dir')
        return None
    intercept, slope, noise = law
    previous = []
    gain = F(0)
    for t, (cuts, row) in enumerate(plan):
        following = []
        total = F(0)
        for j, (p, y) in enumerate(row):
            if t == 0:
                mass = F(1)
                stock = F(model['initial'])
                setup = int(y > stock)
            else:
                mass = stock = F(0)
                for weight, old, a, b in previous:
                    left = max(cuts[j], a)
                    right = min(cuts[j + 1], b)
                    if right < left or (right == left and left == cuts[j+1] and j+1 < len(row)):
                        continue
                    if y < old - left:
                        raise ValueError('Order below available inventory on a reachable history')
                    share = weight * (right - left) / (b - a)
                    mass += share
                    stock += share * (old - (left + right) / 2)
                setup = mass
            if not mass:
                continue
            total += mass
            gain -= model['unit_cost'] * (mass * y - stock) + model['setup'] * setup
            for lo, hi in noise:
                a = intercept + slope * p + lo
                b = intercept + slope * p + hi
                weight = mass / len(noise)
                holding = (max(y - a, 0) ** 2 - max(y - b, 0) ** 2) / (2 * (b - a))
                backlog = (max(b - y, 0) ** 2 - max(a - y, 0) ** 2) / (2 * (b - a))
                gain += weight * (model['price_scale'] * p * (a + b) / 2 - model['hold'] * holding - model['backlog'] * backlog)
                following.append((weight, y, a, b))
        assert total == 1
        previous = following
    return gain / model['T']

def get_panel(model,path):
    file=path.with_name('oracle465.json')
    if not file.is_file():raise NotImplementedError('Missing registered environment in case directory')
    raw=file.read_bytes()
    if hashlib.sha256(raw).hexdigest()!='9ea0ce1e34984aa5696d509eb310b056a06d835719158f92f8b5d19849eb320f':raise NotImplementedError('Registered panel integrity failure')
    rec=json.loads(raw)
    assert set(rec)==set(model)|{'intercept','slope','noise'} and all(rec[k]==v for k,v in model.items())
    A,B=F(rec['intercept']),F(rec['slope'])
    law=[tuple(map(F,row))for row in rec['noise']]
    assert len(law)>=12 and B<0 and all(a<b for a,b in law)and sum(a+b for a,b in law)==0
    l,h=map(F,model['demand_bounds'])
    assert l==A+B+min(a for a,b in law)>0 and h==A+max(b for a,b in law)
    assert model['T']>=52 and min(model[k]for k in ['hold','backlog','setup','unit_cost'])>0
    return A,B,law

def pairs(model,decisions,dist):
    # First order to y every other period; second order to z only if d>cut,
    # otherwise carry forward y-d. No future information enters either decision.
    assert set(decisions)=={'cycles'} and type(decisions['cycles'])==list and len(decisions['cycles'])*2==model['T']
    A,B,noise=dist
    K,C,H,G,S=[F(model[k])for k in ['setup','unit_cost','hold','backlog','price_scale']]
    def bounds(p):
        assert 0<=p<=1
        return [(A+B*p+l,A+B*p+h)for l,h in noise]
    def positive(v):return max(v,F(0))
    def excess_one(y,a,b):return (positive(y-a)**2-positive(y-b)**2)/(2*(b-a))
    def excess_two(y,a,b,u,v):
        return (positive(y-a-u)**3-positive(y-a-v)**3-positive(y-b-u)**3+positive(y-b-v)**3)/(6*(b-a)*(v-u))
    N=len(noise)
    Y=maximum=F(model['initial'])
    profit=F(0);orders=F(0)
    cache={}
    for i,row in enumerate(decisions['cycles']):
        assert set(row)=={'target','price','cut','carry_price','refill_price','refill_to'}
        y,p,c,p0,p1,z=key=tuple(number(row[k])for k in ['target','price','cut','carry_price','refill_price','refill_to'])
        if y<maximum:raise ValueError('First leg orders below possible carryover')
        if i or y>maximum:profit-=K;orders+=1
        profit-=C*(y-Y)
        if key not in cache:
            low,high=map(F,model['demand_bounds'])
            assert low<c<high
            second=[bounds(p0),bounds(p1)]
            val=qty=extra=mass=F(0);peak=None
            for a,b in bounds(p):
                sell=(a+b)/2;over=excess_one(y,a,b)
                val+=(S*p*sell-H*over-G*(over+sell-y))/N
                for buy,(l,h)in enumerate(((a,min(b,c)),(max(c,a),b))):
                    if h<=l:continue
                    if buy and z<y-l:raise ValueError('Refill below carried inventory')
                    y0=y-(l+h)/2
                    branch=(h-l)/(b-a)/N
                    mass+=branch
                    if buy:
                        val-=branch*(C*(z-y0)+K)
                        extra+=branch
                    avg=z if buy else y0
                    for u,v in second[buy]:
                        high=(z if buy else y-l)-u
                        peak=high if peak is None else max(peak,high)
                        left=excess_one(z,u,v) if buy else excess_two(y,l,h,u,v)
                        net=avg-(u+v)/2
                        qty+=branch*net/N
                        val+=branch*(S*(p1 if buy else p0)*(u+v)/2-H*left-G*(left-net))/N
            assert mass==1 and peak is not None
            cache[key]=(val,qty,extra,peak)
        val,Y,extra,maximum=cache[key];profit+=val;orders+=extra
    return profit/model['T'],orders

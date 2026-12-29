"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0363-ORTEC-GROCERY-V2G-689') != 'P0363-ORTEC-GROCERY-V2G-689':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        import hashlib
        path = instance.with_name('native-model.json.gz')
        if not path.is_file():
            return {'passed': None, 'reason': 'Missing registered native-model.json.gz'}
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != '2bdf1500e66d70ad585261f7d2c53bebc88b3f68268b1f8a7a54d979f7015623':
            return {'passed': None, 'reason': 'Registered data mismatch native-model.json.gz'}
        model['_native'] = raw
        value = check_P0363(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Vehicle routes, battery, load and windows for the no-daytime-trade policy', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

class Unknown(Exception):
    pass

class Invalid(Exception):
    pass

def require(c, label):
    if not c:
        raise Invalid(label)

def number(x):
    if type(x) not in (int, float, str) or len(str(x)) > 100:
        raise Unknown('non-scalar')
    n = float(F(str(x)))
    known(math.isfinite(n), 'non-finite')
    return n

def near(x, y, eps=1e-06):
    return abs(x - y) <= eps

def known(c, label):
    if not c:
        raise Unknown(label)

def check_P0363(x, d):
    import gzip
    m = json.loads(gzip.decompress(x['_native']))['model_data']
    c = m['V_c']
    K = m['K']
    dest = m['destination']
    known(c == x['customers'] and K == 40 and (not x['V_s']), 'model data')
    require(m['delta']==x['delta_seconds'] and len(m['T'])==x['periods'],'periods')
    dt=m['delta']
    def exchange(k,i,arrival,soc):
        charge=sale=payout=last=0
        for t in m['T']:
            r=d[f'r[{i},{t},{k}]'];a=d[f'd[{i},{t},{k}]']
            require(r in (0,1) and a in (0,1) and r+a<=1,'trade binary or exclusivity')
            if not (r+a):continue
            require(arrival<=(t-1)*dt+1e-6,'trade before arrival')
            charge+=dt*r;sale+=dt*a;last=t*dt
            require(charge<=B-soc+1e-6 and sale<=soc+1e-6 and -1e-6<=soc+charge-sale<=B+1e-6,'trade energy bounds')
            payout+=r*m['P_re'][str(t)]-a*m['P_dis'][str(t)]
        return soc+charge-sale,payout,last
    arcs = {k: {} for k in range(1, K + 1)}
    seen = []
    for key, v in d.items():
        if key.startswith('x[') and v:
            i, j, k = map(int, key[2:-1].split(','))
            require(v == 1 and i not in arcs[k], 'arc uniqueness')
            arcs[k][i] = j
    B = m['B']
    unit = B / number(d['b[0,1]'])
    known(unit in (60.0, 1.0), 'battery time units')
    cost = 0
    for k in range(1, K + 1):
        last = 0
        load = m['Q']
        soc = B

        def val(a, i):
            return number(d[f'{a}[{i},{k}]'])
        for i in c + [0, dest]:
            require(m['e'][str(i)] <= val('tau', i) <= m['l'][str(i)] and -1e-06 <= val('b', i) * unit <= B + 1e-06 and (0 <= val('u', i) <= m['Q']), 'time, battery or load bounds')
        while True:
            require(near(load, val('u', last)) and near(soc, unit * val('b', last), 1e-05), 'payload or battery')
            if last in (0,dest):
                require(last or abs(val('tau',0))<1e-6,'initial time')
                soc,bill,end=exchange(k,last,val('tau',last),soc)
                cost+=bill
            if last == dest:
                break
            require(last in arcs[k], 'disconnected route')
            nxt = arcs[k].pop(last)
            if not last:require(end+m['t']['0'][str(nxt)]<=val('tau',nxt)+1e-6,'depot time')
            a = str(last)
            b = str(nxt)
            if nxt != dest:
                seen.append(nxt)
            require(val('tau', last) + m['s'][a] + m['t'][a][b] <= val('tau', nxt) + 1e-06, 'route times')
            load -= m['q'][a]
            soc -= m['f'][a][b]
            last = nxt
        require(not arcs[k], 'extra disconnected arcs')
        cost += (B - soc) * m['P_night']
    require(sorted(c) == sorted(seen), 'customer coverage')
    return cost

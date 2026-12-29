"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I016') != 'I016':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        import hashlib
        digests = {'vertices': ('54b74873aa0655acef7b7999cf59b578', '5cd341a0fee36501161fed13afdf1ffc'), 'arcs': ('cffec5d2571fa1da7b749694f883a09a', '3dadfc2469780106072f0853f1407a42'), 'od': ('39c5b3812cad9492d0a80e683142a66c', 'be82ff5aaf2de05fec765ba35e1ba215')}
        for table, parts in digests.items():
            import os
            from pathlib import Path
            folder=Path(os.environ.get('ORTOPIA_EMPIRICAL_DIR') or instance.parent)
            f=instance.with_name(table+'.tsv')
            raw=(f if f.is_file() else folder/(table+'.tsv')).read_bytes()
            if hashlib.sha256(raw).hexdigest() != ''.join(parts):
                return {'passed': None, 'reason': 'Wrong registered graph table ' + table}
            model['_' + table] = [tuple(map(int, line.split())) for line in raw.splitlines()]
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import Counter
from fractions import Fraction as F

def verify(i, d):
    vertices, arcs, od = (i['_vertices'], i['_arcs'], set(i['_od']))
    assert len(od) == i['od'] and len(vertices) == i['nodes'] and (len(arcs) == i['physical_arcs'])
    opened = set(d['projects'])
    assert all((type(j) is int for j in opened)) and len(opened) == len(d['projects'])
    costs = Counter()
    for _, _, t, p in arcs:
        if p >= 0:
            costs[p] += t
    assert opened <= set(costs) and sum((costs[j] for j in opened)) <= i['edge_budget_ticks']
    assert len(d['routes_tsv']) == len(od)
    T = 10 ** 15
    MAX = 30 * T
    assert i["original_projects"]==len(costs)
    link={}
    if 'phase_nodes' in i:
        import hashlib
        assert hashlib.sha256(json.dumps(i["phase_nodes"],sort_keys=True,separators=(',',':')).encode()).hexdigest()=='a70c63db40277848e941a686fc534672b5266404b074f4b5ce9867f3daa12ac3'
        z=set(d["protected_phases"])
        assert len(z)==len(d["protected_phases"]) and all(type(n)==int for n in z)
        phase={w['node']:w for w in i["phase_nodes"]}
        assert z<=set(phase)
        assert sum(phase[u]['cost'] for u in z)<=i["new_signal_budget"],"Node budget"
        for u,w in phase.items():
            assert vertices[u][0]==w['published_id'] and w['cost']==len(set(w['conflict_arms']))>0
            assert w['incoming']==[k for k,(x,y,t,p) in enumerate(arcs) if y==u and p>=0]
            assert w['incident']==[k for k,(x,y,t,p) in enumerate(arcs) if u in (x,y) and p>=0]
            for k in w['incoming']:
                link[k]=(u,{arcs[h][3] for h in w['incident']})
    else:
        assert i["new_signal_budget"] == 0
    assert F(str(i["budget_length_km"]))*4*T == i["edge_budget_ticks"]
    t1 = i["T1"]
    b1,b2=F(str(i["beta1"])),F(str(i["beta2"]))
    assert type(t1)is int and 0<t1<MAX and 0<b1<=b2
    assert 1+(b2-b1)*t1-b2*MAX==0
    den=math.lcm(b1.denominator,b2.denominator)
    n1,n2=int(b1*den),int(b2*den)
    score = 0
    seen = set()
    for line in d['routes_tsv']:
        u, v, t, walk = line.strip().split('\t')
        u, v, t = (int(u), int(v), int(t))
        assert (u, v) in od and (u, v) not in seen
        seen.add((u, v))
        if walk == '-':
            assert 'phase_nodes' not in i and t == MAX
            continue
        assert t <= MAX
        a = u
        elapsed = 0
        visited = {u}
        for key in walk.split(','):
            index = int(key)
            assert 0 <= index < len(arcs)
            start, end, duration, p = arcs[index]
            assert a == start and end not in visited and (p < 0 or p in opened)
            if index in link:
                node,needed=link[index]
                assert node in z or needed<=opened, "Uncovered incoming candidate edge at a phase-controlled junction"
            visited.add(end)
            a = end
            elapsed += duration
        assert a == v and t == elapsed
        score += vertices[v][2] * min(den - n1*t, den + (n2-n1)*t1 - n2*t)
    return F(score, den)

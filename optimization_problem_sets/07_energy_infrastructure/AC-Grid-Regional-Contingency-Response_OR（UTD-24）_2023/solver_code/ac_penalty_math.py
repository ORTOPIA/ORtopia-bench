"""Original generation formulas for AC flows and segmented costs."""
import cmath
import math
import copy

def require(test, message):
    if not test:
        raise ValueError(message)

def ac_flow(rec, typ, v, theta, complex_check=False):
    i, j = str(rec['I']), str(rec['J'])
    vo, vd = v[i], v[j]
    if typ == 'line':
        rr, xx = rec['R'], rec['X']
    else:
        rr, xx = rec['R12'], rec['X12']
    y = 1 / complex(rr, xx)
    if complex_check:
        uo, ud = cmath.rect(vo, theta[i]), cmath.rect(vd, theta[j])
        if typ == 'line':
            io = y * (uo - ud) + complex(0, rec['B'] / 2) * uo
            id_ = y * (ud - uo) + complex(0, rec['B'] / 2) * ud
        else:
            tap = cmath.rect(rec['WINDV1'] / rec['WINDV2'], rec['ANG1'] * math.pi / 180)
            io = (y / abs(tap) ** 2 + complex(rec['MAG1'], rec['MAG2'])) * uo - y / tap.conjugate() * ud
            id_ = y * ud - y / tap * uo
        so, sd = uo * io.conjugate(), ud * id_.conjugate()
        return dict(po=so.real, qo=so.imag, pd=sd.real, qd=sd.imag)
    gg, bb = y.real, y.imag
    a = theta[i] - theta[j]
    if typ == 'line':
        cc, ss = vo * vd * math.cos(a), vo * vd * math.sin(a)
        return dict(po=gg * vo ** 2 - gg * cc - bb * ss,
                    qo=-(bb + rec['B'] / 2) * vo ** 2 + bb * cc - gg * ss,
                    pd=gg * vd ** 2 - gg * cc + bb * ss,
                    qd=-(bb + rec['B'] / 2) * vd ** 2 + bb * cc + gg * ss)
    tap = rec['WINDV1'] / rec['WINDV2']
    a -= rec['ANG1'] * math.pi / 180
    cc, ss = vo * vd * math.cos(a), vo * vd * math.sin(a)
    return dict(po=(gg / tap ** 2 + rec['MAG1']) * vo ** 2 - gg / tap * cc - bb / tap * ss,
                qo=-(bb / tap ** 2 + rec['MAG2']) * vo ** 2 + bb / tap * cc - gg / tap * ss,
                pd=gg * vd ** 2 - gg / tap * cc + bb / tap * ss,
                qd=-bb * vd ** 2 + bb / tap * cc + gg / tap * ss)

def split_segments(value, cap):
    require(value >= 0 and math.isfinite(value), 'Invalid aggregate slack')
    first = min(value, cap[0])
    second = min(max(0.0, value - first), cap[1])
    return [first, second, max(0.0, value - first - second)]

def complete_case(data, core, k):
    d, r = data['derived'], data['raw']
    s = d['sets']
    st = copy.deepcopy(core)
    gs = s['G'] if k is None else s['G_k'][k]
    for g in s['G_primitive']:
        if g not in gs:
            st['p'][g] = st['q'][g] = 0.0
    st.update(flow={'line': {}, 'transformer': {}}, bus_slacks={}, branch_slacks={'line': {}, 'transformer': {}})
    outgoing = {i: [0.0, 0.0] for i in s['I']}
    cp = 0.0
    for typ, family, setname in (('line', 'lines', 'E'), ('transformer', 'transformers', 'F')):
        active = s[setname] if k is None else s[setname + '_k'][k]
        for key in s[setname]:
            slack = 0.0
            if key in active:
                rec = r[family][key]
                fl = ac_flow(rec, typ, st['v'], st['theta'])
                st['flow'][typ][key] = fl
                coeff = d[family][key]
                name = ('R_' if typ == 'line' else 's_') + ('upper' if k is None else 'k_upper')
                for end, field in (('o', 'I'), ('d', 'J')):
                    i = str(rec[field])
                    rating = coeff[name] * (st['v'][i] if typ == 'line' else 1)
                    slack = max(slack, math.hypot(fl['p' + end], fl['q' + end]) - rating)
                    for ix, x in enumerate('pq'):
                        outgoing[i][ix] += fl[x + end]
            cap = d['penalty_caps'][typ][key]
            parts = split_segments(slack, cap)
            st['branch_slacks'][typ][key] = {'aggregate': slack, 'segments': parts}
            if key in active:
                cp += sum(a * b for a, b in zip(parts, d['penalty_prices']['S']))
    for i in s['I']:
        bd = d['buses'][i]
        busgens = [g for g in gs if str(r['generators'][g]['I']) == i]
        rp = sum(st['p'][g] for g in busgens) - bd['p_load'] - bd['G_FS'] * st['v'][i] ** 2 - outgoing[i][0]
        rq = sum(st['q'][g] for g in busgens) - bd['q_load'] + (bd['B_FS'] + st['b'][i]) * st['v'][i] ** 2 - outgoing[i][1]
        st['bus_slacks'][i] = {}
        for x, residual in (('P+', rp), ('P-', -rp), ('Q+', rq), ('Q-', -rq)):
            slack = max(0.0, residual)
            parts = split_segments(slack, d['penalty_caps']['bus'][i][x])
            st['bus_slacks'][i][x] = {'aggregate': slack, 'segments': parts}
            cp += sum(a * b for a, b in zip(parts, d['penalty_prices'][x[0]]))
    st['c_sigma'] = cp
    return st

def assemble_witness(data, core):
    d = data['derived']
    w = {'base': complete_case(data, core['base'], None), 'contingencies': {}, 'cost': {}}
    for k in d['sets']['K']:
        w['contingencies'][k] = complete_case(data, core['contingencies'][k], k)
    for g in d['sets']['G']:
        gd, power = d['generators'][g], core['base']['p'][g]
        xs, ys = gd['p_samples'], gd['c_samples']
        weights = [0.0] * len(xs)
        for j in range(len(xs) - 1):
            if xs[j] <= power <= xs[j + 1]:
                weights[j + 1] = (power - xs[j]) / (xs[j + 1] - xs[j])
                weights[j] = 1 - weights[j + 1]
                break
        require(sum(weights) > .99, 'Reference dispatch outside cost hull')
        w['cost'][g] = {'weights': weights, 'c': sum(a * b for a, b in zip(weights, ys))}
    update_objective(data, w)
    return w

def update_objective(data, w):
    w['objective'] = (sum(x['c'] for x in w['cost'].values()) + .5 * w['base']['c_sigma']
                      + .5 / data['derived']['contingency_count'] * sum(x['c_sigma'] for x in w['contingencies'].values()))

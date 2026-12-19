#!/usr/bin/env python3
"""Generate complete joint SCACOPF inputs and verify all supplied outages before publication."""

import cmath
import copy
import hashlib
import json
import math
import random
from fractions import Fraction


TOL = 2e-9


MIB = 1024 * 1024


CONSTRUCTION_BUDGET = 256 * MIB


INPUT_BUDGET = 16 * MIB


WITNESS_BUDGET = 16 * MIB


SIGNS = ('P+', 'P-', 'Q+', 'Q-')


ENCODER = json.JSONEncoder(sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False)


def require(test, message):
    if not test:
        raise ValueError(message)


def compact(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False)


def digest(x):
    return hashlib.sha256(compact(x).encode('ascii')).hexdigest()


def byte_count(x):
    return sum(len(piece.encode('ascii')) for piece in ENCODER.iterencode(x)) + 1


def finite_tree(x):
    if isinstance(x, dict):
        for value in x.values():
            finite_tree(value)
    elif isinstance(x, list):
        for value in x:
            finite_tree(value)
    elif type(x) in (int, float):
        require(math.isfinite(x), 'Nonfinite numeric value')


def planning(m, participants):
    # These counts are computed before any equipment or scenario records exist.
    B = J = m
    K, C, D, H = 2 * m + 1, 2 * m + 2, m + 1, 3 * m
    T = D
    for _ in range(m + 1):
        T += D - 1                 # all line and transformer outages
    for _ in range(m):
        T += D                     # all generator outages
    Q = 2 * m * m
    P = participants
    V = C * (19 * B + 2 * J + 4 * D + 1) + 4 * T + J + H + K
    eq = (Q-P) + 4 * T + (6 * B + D + 1) * C + 3 * J + 1
    rows = eq + 2 * T + 2 * (P + Q)
    # Exact scalar overhead in the supplied solver build(), without angle lifts.
    overhead = 5 * B * C + 4 * T + P + Q
    backend_v, backend_rows = V + overhead, rows + overhead + 1
    allowance = 4096 * (backend_v + backend_rows)
    require(allowance <= CONSTRUCTION_BUDGET, 'Construction planning budget exceeded')
    # A deliberately generous serialization estimate, not a measured byte count.
    serialized_estimate = 1024 * (B * C + D * C + J * C + H) + 65536
    require(serialized_estimate < INPUT_BUDGET, 'Serialized-data planning budget exceeded')
    return {
        'dimensions': {'B': B, 'J': J, 'K': K, 'C': C, 'D': D, 'T': T,
                       'H': H, 'P': P, 'Q': Q, 'L': 0},
        'recurrence': 'N(0)=1; N(j)=N(j-1)+1. T(0)=D; T(j)=T(j-1)+D_kj.',
        'applicability': 'One base block and all individual outages; not a recursive history tree.',
        'physical_variables': V,
        'physical_equalities_excluding_variable_bounds': eq,
        'physical_nonbound_rows': rows,
        'rows_if_explicit_outaged_generator_zero_equalities_are_added': rows + 2 * m,
        'supplied_solver_backend_variables': backend_v,
        'supplied_solver_backend_nonbound_rows': backend_rows,
        'backend_count_note': 'Analytic count of build(); not measured through Gurobi. Angle lifts are reported, not solver variables.',
        'planning_bytes_at_4096_per_backend_variable_or_row': allowance,
        'estimated_serialized_input_bytes': serialized_estimate,
        'construction_budget_bytes': CONSTRUCTION_BUDGET,
        'serialized_input_budget_bytes': INPUT_BUDGET,
        'witness_budget_bytes': WITNESS_BUDGET,
        'solve_time_guarantee': False,
    }


def frozen_part(data):
    out = copy.deepcopy({k: data[k] for k in ('system', 'raw', 'penalty')})
    for rec in out['raw']['buses'].values():
        for field in ('NVLO','NVHI','EVLO','EVHI'): rec.pop(field, None)
    for rec in out['raw']['generators'].values():
        for field in ('PB','PT','QB','QT'): rec.pop(field, None)
    for rec in out['raw']['lines'].values():
        for field in ('RATEA','RATEC'): rec.pop(field, None)
    for rec in out['raw']['transformers'].values():
        for field in ('RATA1','RATC1'): rec.pop(field, None)
    for rec in out['raw']['switched_shunts'].values():
        rec.pop('B',None)
    return out


def make_primary(m, rng):
    raw = {k: {} for k in ('buses', 'generators', 'lines', 'transformers',
                           'switched_shunts', 'inl', 'contingencies')}
    raw.update(loads=[], fixed_shunts=[], cost={'dispatch': {}, 'dispatch_tables': {}, 'cost_tables': {}})
    for i in range(1, m + 1):
        lo, hi = rng.uniform(.943, .957), rng.uniform(1.043, 1.057)
        raw['buses'][str(i)] = dict(AREA=1+(i-1)*3//m, BASKV=230.0, NVLO=lo, NVHI=hi,
                                   EVLO=lo - .02, EVHI=hi + .02)
        raw['loads'].append(dict(I=i, STATUS=1, PL=rng.uniform(68, 92), QL=rng.uniform(17, 28)))
        raw['fixed_shunts'].append(dict(I=i, STATUS=1, GL=rng.uniform(.025, .09), BL=rng.uniform(.2, .8)))
        raw['switched_shunts'][str(i)] = dict(STAT=1, N=[1, 2, 0, 0, 0, 0, 0, 0],
                                             B=[-rng.uniform(2, 4), rng.uniform(1.5, 3), 0, 0, 0, 0, 0, 0])
        g = compact([i, 'G1'])
        pt = rng.uniform(165, 195)
        raw['generators'][g] = dict(I=i, ID='G1', STAT=1, PB=0.0, PT=pt,
                                     QB=-rng.uniform(65, 85), QT=rng.uniform(65, 85))
        raw['inl'][g] = {'R': rng.uniform(.65, 1.35)}
        cid, tid = 'C' + str(i), 'D' + str(i)
        intercept, slope1, increment = rng.uniform(40, 110), rng.uniform(14, 28), rng.uniform(8, 20)
        xs = [0.0, pt / 2, pt]
        ys = [intercept, intercept + slope1 * pt / 2,
              intercept + slope1 * pt / 2 + (slope1 + increment) * pt / 2]
        raw['cost']['dispatch'][g] = {'DSPTBL': tid}
        raw['cost']['dispatch_tables'][tid] = {'CTBL': cid}
        raw['cost']['cost_tables'][cid] = {'NPAIRS': 3, 'X': xs, 'Y': ys}
    for i in range(1, m + 1):
        j = i % m + 1
        key = compact([i, j, 'L1'])
        raw['lines'][key] = dict(I=i, J=j, CKT='L1', ST=1, R=rng.uniform(.009, .022),
                                 X=rng.uniform(.145, .215), B=rng.uniform(.022, .042))
    j = 2 if m == 3 else 1 + m // 2
    key = compact([1, j, 'T1'])
    raw['transformers'][key] = dict(I=1, J=j, CKT='T1', STAT=1,
        R12=rng.uniform(.008, .018), X12=rng.uniform(.14, .20),
        MAG1=rng.uniform(.0002, .0007), MAG2=-rng.uniform(.001, .003),
        WINDV1=rng.uniform(.992, 1.008), WINDV2=1.0,
        ANG1=rng.choice([-1, 1]) * rng.uniform(.3, .75))
    for typ, family in (('line', 'lines'), ('transformer', 'transformers'), ('generator', 'generators')):
        for index, key in enumerate(raw[family], 1):
            raw['contingencies'][typ + '_' + str(index).zfill(2)] = {'type': typ, 'equipment': key}
    table = {x + 'Viol' + y: ([2, 50, '+inf'] if y == 'Max' else [1000, 5000, 1000000])
             for x in 'PQS' for y in ('Max', 'Cost')}
    data = {'system': {'sbase': 100.0, 'reference_bus': 1}, 'raw': raw,
            'penalty': {'delta': .5, 'segments': [1, 2, 3], 'table': table}}
    # Limits are not primary random data. They will be calibrated only AFTER
    # all scenario witnesses exist. Cost samples remain frozen, independent data.
    for rec in raw['cost']['cost_tables'].values():
        oldx = rec['X'][:]
        slopes = [(rec['Y'][j+1]-rec['Y'][j])/(oldx[j+1]-oldx[j]) for j in range(2)]
        y0 = rec['Y'][0]
        mid = rng.uniform(65.0, 100.0)
        rec['X'] = [0.0, mid, 400.0]
        rec['Y'] = [y0, y0+mid*slopes[0], y0+mid*slopes[0]+(400-mid)*slopes[1]]
    for rec in raw['buses'].values():
        for field in ('NVLO','NVHI','EVLO','EVHI'): rec.pop(field)
    for rec in raw['generators'].values():
        for field in ('PB','PT','QB','QT'): rec.pop(field)
    for rec in raw['switched_shunts'].values():
        rec['N'] = [1,1,0,0,0,0,0,0]
        rec.pop('B')
    return data


def materialize(data):
    r, sb = data['raw'], data['system']['sbase']
    # JSON object member order is not a mathematical index order. Use the same
    # stable ordering before serialization and after sort_keys=True round trips.
    I, E, F, G, K = (sorted(r[name]) for name in ('buses','lines','transformers','generators','contingencies'))
    # This generator's complete family has no inactive primitive equipment.
    require(all(x['ST'] == 1 for x in r['lines'].values()), 'Unexpected inactive line')
    require(all(x['STAT'] == 1 for fam in ('transformers', 'generators') for x in r[fam].values()), 'Unexpected inactive equipment')
    Ek, Fk, Gk, Ak, Gp = {}, {}, {}, {}, {}
    for k, ev in r['contingencies'].items():
        typ, key = ev['type'], ev['equipment']
        Ek[k] = [e for e in E if not (typ == 'line' and e == key)]
        Fk[k] = [f for f in F if not (typ == 'transformer' and f == key)]
        Gk[k] = [g for g in G if not (typ == 'generator' and g == key)]
        rec = r[{'line': 'lines', 'transformer': 'transformers', 'generator': 'generators'}[typ]][key]
        endpoints = [rec['I']] if typ == 'generator' else [rec['I'], rec['J']]
        Ak[k] = sorted({r['buses'][str(i)]['AREA'] for i in endpoints})
        Gp[k] = [g for g in Gk[k] if r['buses'][str(r['generators'][g]['I'])]['AREA'] in Ak[k]]
    gd, Hg = {}, {}
    for g, rec in r['generators'].items():
        a = dict(zip(('p_lower', 'p_upper', 'q_lower', 'q_upper'),
                     (rec[f] / sb for f in ('PB', 'PT', 'QB', 'QT'))))
        tid = r['cost']['dispatch'][g]['DSPTBL']
        samples = r['cost']['cost_tables'][r['cost']['dispatch_tables'][tid]['CTBL']]
        a.update(alpha=r['inl'][g]['R'], p_samples=[x / sb for x in samples['X']], c_samples=list(samples['Y']))
        gd[g], Hg[g] = a, list(range(1, samples['NPAIRS'] + 1))
    sets = dict(A=sorted({b['AREA'] for b in r['buses'].values()}), E_primitive=E, F_primitive=F,
                G_primitive=G, I=I, K=K, H=sorted({h for hs in Hg.values() for h in hs}),
                E=E, F=F, G=G, E_k=Ek, F_k=Fk, G_k=Gk, A_k=Ak, G_k_P=Gp, H_g=Hg)
    bd = {}
    for i, b in r['buses'].items():
        bd[i] = dict(v_lower=b['NVLO'], v_upper=b['NVHI'], v_k_lower=b['EVLO'], v_k_upper=b['EVHI'],
                     p_load=0.0, q_load=0.0, G_FS=0.0, B_FS=0.0, b_CS_lower=0.0, b_CS_upper=0.0)
    for family, pairs in (('loads', [('PL', 'p_load'), ('QL', 'q_load')]),
                          ('fixed_shunts', [('GL', 'G_FS'), ('BL', 'B_FS')])):
        for rec in r[family]:
            if rec['STATUS'] == 1:
                for src, dst in pairs:
                    bd[str(rec['I'])][dst] += rec[src] / sb
    for i, rec in r['switched_shunts'].items():
        if rec['STAT']:
            for n, b in zip(rec['N'], rec['B']):
                value = n * b / sb
                if value == 0:
                    break
                bd[i]['b_CS_lower'] += min(0, value)
                bd[i]['b_CS_upper'] += max(0, value)
    ld, td = {}, {}
    for e, rec in r['lines'].items():
        den = rec['R'] ** 2 + rec['X'] ** 2
        ld[e] = dict(G=rec['R'] / den, B=-rec['X'] / den, B_CH=rec['B'],
                     R_upper=rec['RATEA'] / sb, R_k_upper=rec['RATEC'] / sb)
    for f, rec in r['transformers'].items():
        den = rec['R12'] ** 2 + rec['X12'] ** 2
        td[f] = dict(G=rec['R12'] / den, B=-rec['X12'] / den, G_M=rec['MAG1'], B_M=rec['MAG2'],
                     tau=rec['WINDV1'] / rec['WINDV2'], theta=rec['ANG1'] * math.pi / 180,
                     s_upper=rec['RATA1'] / sb, s_k_upper=rec['RATC1'] / sb)
    topo = {'i_e_o': {e: x['I'] for e, x in r['lines'].items()},
            'i_e_d': {e: x['J'] for e, x in r['lines'].items()},
            'i_f_o': {f: x['I'] for f, x in r['transformers'].items()},
            'i_f_d': {f: x['J'] for f, x in r['transformers'].items()},
            'i_g': {g: x['I'] for g, x in r['generators'].items()},
            'a_i': {i: x['AREA'] for i, x in r['buses'].items()}}
    for prefix, keys, family, km in (('E', E, 'lines', Ek), ('F', F, 'transformers', Fk)):
        for end, field in (('o', 'I'), ('d', 'J')):
            topo[prefix + '_i_' + end] = {i: [e for e in keys if str(r[family][e][field]) == i] for i in I}
            topo[prefix + '_ik_' + end] = {k: {i: [e for e in topo[prefix + '_i_' + end][i] if e in km[k]] for i in I} for k in K}
    topo['G_i'] = {i: [g for g in G if str(r['generators'][g]['I']) == i] for i in I}
    topo['G_ik'] = {k: {i: [g for g in topo['G_i'][i] if g in Gk[k]] for i in I} for k in K}
    topo['I_a'] = {str(a): [i for i in I if r['buses'][i]['AREA'] == a] for a in sets['A']}
    cap = [2 / sb, 50 / sb, '+inf']
    bc = {i: {x: list(cap) for x in SIGNS} for i in I}
    caps = {'bus': bc, 'line': {e: list(cap) for e in E}, 'transformer': {f: list(cap) for f in F},
            'bus_k': {k: copy.deepcopy(bc) for k in K},
            'line_k': {k: {e: list(cap) for e in E} for k in K},
            'transformer_k': {k: {f: list(cap) for f in F} for k in K}}
    return dict(sets=sets, topology=topo, buses=bd, generators=gd, lines=ld, transformers=td,
                penalty_prices={x: [v * sb for v in data['penalty']['table'][x + 'ViolCost']] for x in 'PQS'},
                penalty_caps=caps, contingency_count=len(K))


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


def _linear_solve(matrix, rhs):
    """Pivoted elimination for the small Newton equation, not an optimizer."""
    a = [list(row)+[float(b)] for row,b in zip(matrix,rhs)]
    n = len(a)
    for j in range(n):
        pivot = max(range(j,n), key=lambda i: abs(a[i][j]))
        require(abs(a[pivot][j]) > 1e-12, 'Singular active-balance Jacobian')
        a[j],a[pivot] = a[pivot],a[j]
        factor = a[j][j]
        a[j] = [x/factor for x in a[j]]
        for i in range(n):
            if i != j:
                factor = a[i][j]
                a[i] = [x-factor*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]


def _case_flows(data, v, theta, event=None):
    outgoing = {i:[0.0,0.0] for i in data['raw']['buses']}
    flows = {'line':{},'transformer':{}}
    for typ,family in (('line','lines'),('transformer','transformers')):
        for key,rec in data['raw'][family].items():
            if event and event['type']==typ and event['equipment']==key:
                continue
            value = ac_flow(rec,typ,v,theta)
            flows[typ][key] = value
            for end,field in (('o','I'),('d','J')):
                for j,x in enumerate('pq'):
                    outgoing[str(rec[field])][j] += value[x+end]
    return outgoing,flows


def reference_core(data):
    r,sb=data['raw'],data['system']['sbase']
    buses=list(r['buses']); m=len(buses)
    v={i:1+.003*math.sin(2*math.pi*j/m+.4) for j,i in enumerate(buses)}
    theta={i:.018*math.sin(2*math.pi*j/m) for j,i in enumerate(buses)}
    reference=str(data['system']['reference_bus'])
    theta[reference]=0.0
    load={i:[0.0,0.0] for i in buses};fixed={i:[0.0,0.0] for i in buses}
    for rec in r['loads']:
        if rec['STATUS']:
            for j,key in enumerate(('PL','QL')):load[str(rec['I'])][j]+=rec[key]/sb
    for rec in r['fixed_shunts']:
        if rec['STATUS']:
            for j,key in enumerate(('GL','BL')):fixed[str(rec['I'])][j]+=rec[key]/sb
    outgoing,_=_case_flows(data,v,theta)
    p={};q={}
    for g,rec in r['generators'].items():
        i=str(rec['I'])
        p[g]=load[i][0]+fixed[i][0]*v[i]**2+outgoing[i][0]
        q[g]=load[i][1]-fixed[i][1]*v[i]**2+outgoing[i][1]
        require(p[g]>0,'Frozen primary data produce nonpositive base generation')
    base=dict(v=v,theta=theta,b={i:0.0 for i in buses},p=p,q=q,Delta=0.0)
    result={'base':base,'contingencies':{},'construction_iterations':{}}
    response=responders(data)
    moving=[i for i in buses if i!=reference]
    for k,event in r['contingencies'].items():
        survivors=[g for g in r['generators'] if not(event['type']=='generator' and event['equipment']==g)]
        responding=set(response[k])
        lost=p[event['equipment']] if event['type']=='generator' else 0.0
        initial_delta=lost/sum(r['inl'][g]['R'] for g in responding)
        x=[theta[i] for i in moving]+[initial_delta]
        def residual(point):
            angles={reference:0.0,**dict(zip(moving,point[:-1]))}
            total,_=_case_flows(data,v,angles,event)
            genp={g:(p[g]+(g in responding)*r['inl'][g]['R']*point[-1] if g in survivors else 0.0) for g in r['generators']}
            return [sum(genp[g] for g in survivors if str(r['generators'][g]['I'])==i)-load[i][0]-fixed[i][0]*v[i]**2-total[i][0] for i in buses]
        for iteration in range(50):
            f=residual(x);norm=max(map(abs,f))
            if norm<2e-13:break
            # Differentiate the same active-balance residual used by the damped Newton
            # step. A branch touches only the angle coordinates of its two buses.
            if m >= 64:
                import numpy as np
                jac=np.zeros((m,m)); row={bus:i for i,bus in enumerate(buses)}
                col={bus:i for i,bus in enumerate(moving)}
                angles={reference:0., **dict(zip(moving,x[:-1]))}
                for generator in responding:
                    jac[row[str(r['generators'][generator]['I'])],-1]+=r['inl'][generator]['R']
                for typ,family in [('line','lines'),('transformer','transformers')]:
                    for equipment,branch in r[family].items():
                        if event['type']==typ and event['equipment']==equipment:
                            continue
                        a,b=str(branch['I']),str(branch['J'])
                        if typ=='line':
                            adm=1/complex(branch['R'],branch['X']);tap=1.;shift=0.
                        else:
                            adm=1/complex(branch['R12'],branch['X12'])
                            tap=branch['WINDV1']/branch['WINDV2'];shift=math.radians(branch['ANG1'])
                        phase=angles[a]-angles[b]-shift
                        cc=v[a]*v[b]*math.cos(phase)/tap;ss=v[a]*v[b]*math.sin(phase)/tap
                        deriv_a=adm.real*ss-adm.imag*cc
                        deriv_b=adm.real*ss+adm.imag*cc
                        for coord,sign in [(a,-1.),(b,1.)]:
                            if coord!=reference:
                                jac[row[a],col[coord]]+=sign*deriv_a
                                jac[row[b],col[coord]]+=sign*deriv_b
                direction=np.linalg.solve(jac,-np.asarray(f)).tolist()
            else:
                columns=[]
                for j,value in enumerate(x):
                    step=1e-6*max(1,abs(value));xp=x[:];xm=x[:];xp[j]+=step;xm[j]-=step
                    fp,fm=residual(xp),residual(xm)
                    columns.append([(a-b)/(2*step) for a,b in zip(fp,fm)])
                jac=list(map(list,zip(*columns)))
                direction=_linear_solve(jac,[-z for z in f])
            damping=1.0
            while damping>=2**-20:
                trial=[a+damping*b for a,b in zip(x,direction)]
                if max(map(abs,residual(trial)))<norm:
                    x=trial;break
                damping*=.5
            else:raise ValueError('Newton line search failed for '+k)
        else:raise ValueError('Active balance root did not converge for '+k)
        angles={reference:0.0,**dict(zip(moving,x[:-1]))}
        outgoing,_=_case_flows(data,v,angles,event)
        cp={g:(p[g]+(g in responding)*r['inl'][g]['R']*x[-1] if g in survivors else 0.0) for g in r['generators']}
        cq={g:0.0 for g in r['generators']};cb={i:0.0 for i in buses}
        for i in buses:
            online=[g for g in survivors if str(r['generators'][g]['I'])==i]
            need=load[i][1]-fixed[i][1]*v[i]**2+outgoing[i][1]
            if online:
                for g in online:cq[g]=need/len(online)
            else:
                cb[i]=need/v[i]**2
        result['contingencies'][k]=dict(v=copy.deepcopy(v),theta=angles,b=cb,p=cp,q=cq,Delta=x[-1])
        result['construction_iterations'][k]=iteration
    return result


def calibrate_ratings(data, core, rng):
    """Only bounds are assigned after full AC-balanced witnesses exist."""
    raw,sb=data['raw'],data['system']['sbase']
    cases=[(None,core['base'])]+list(core['contingencies'].items())
    trace=[]
    for i,rec in raw['buses'].items():
        values=[st['v'][i] for _,st in cases]
        rec.update(NVLO=min(values)-.025,NVHI=max(values)+.025,EVLO=min(values)-.035,EVHI=max(values)+.035)
        vals=[st['b'][i] for _,st in cases]
        margin=max(.01,.12*max(map(abs,vals)))
        low=min(0.0,min(vals))-margin;high=max(0.0,max(vals))+margin
        raw['switched_shunts'][i]['B']=[low*sb,high*sb,0,0,0,0,0,0]
        trace.append({'family':'continuous_shunt','bus':i,'witness_range':[min(vals),max(vals)],'bounds':[low,high],'margin':margin})
    for g,rec in raw['generators'].items():
        ps=[st['p'][g] for _,st in cases if st['p'][g]!=0.0]
        qs=[st['q'][g] for k,st in cases if not(k is not None and raw['contingencies'][k]['type']=='generator' and raw['contingencies'][k]['equipment']==g)]
        require(min(ps)>0 and max(ps)<3.5,'Witness generation outside frozen cost support')
        util=rng.uniform(.84,.93)
        margin=max(.04,.12*(max(qs)-min(qs)),.1*max(map(abs,qs)))
        rec.update(PB=0.0,PT=max(ps)/util*sb,QB=(min(0.0,min(qs))-margin)*sb,QT=(max(0.0,max(qs))+margin)*sb)
        trace.append({'family':'generator','equipment':g,'maximum_p_pu':max(ps),'upper_p_pu':rec['PT']/sb,'peak_utilization':util,'q_range':[min(qs),max(qs)],'q_bounds':[rec['QB']/sb,rec['QT']/sb]})
    for typ,family,fields in (('line','lines',('RATEA','RATEC')),('transformer','transformers',('RATA1','RATC1'))):
        for key,rec in raw[family].items():
            needs=[]
            for k,st in cases:
                event=raw['contingencies'].get(k)
                if event and event['type']==typ and event['equipment']==key:continue
                fl=ac_flow(rec,typ,st['v'],st['theta'])
                value=max(math.hypot(fl['p'+end],fl['q'+end])/(st['v'][str(rec[field])] if typ=='line' else 1.0) for end,field in (('o','I'),('d','J')))
                needs.append((k,value))
            normal=next(x for k,x in needs if k is None)
            emergency=max(x for k,x in needs if k is not None)
            require(normal>.003 and emergency>.003,'Negligible branch workload')
            nbound=normal/rng.uniform(.80,.92)
            ebound=max(emergency/rng.uniform(.84,.93),nbound*1.02)
            rec[fields[0]],rec[fields[1]]=nbound*sb,ebound*sb
            trace.append({'family':'thermal','type':typ,'equipment':key,'fields':list(fields),'normal_required_pu':normal,'all_contingency_maximum_required_pu':emergency,'chosen_physical_bounds':[rec[f] for f in fields],'normal_utilization':normal/nbound,'emergency_utilization':emergency/ebound,'binding_contingency':max(((k,x) for k,x in needs if k is not None),key=lambda a:a[1])[0]})
    return trace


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


class Checks:
    def __init__(self):
        self.stats = {}
        self.allowed_rating_violations = []

    def row(self, family):
        return self.stats.setdefault(family, {'count': 0, 'max_absolute_equality_residual': 0.0,
            'max_normalized_violation': 0.0, 'minimum_normalized_inequality_slack': None,
            'minimum_raw_inequality_slack': None, 'active_inequality_count': 0})

    def eq(self, family, lhs, rhs):
        require(math.isfinite(lhs) and math.isfinite(rhs), family + ': nonfinite equality')
        a = self.row(family)
        residual = abs(lhs - rhs)
        norm = residual / max(1.0, abs(lhs), abs(rhs))
        a['count'] += 1
        a['max_absolute_equality_residual'] = max(a['max_absolute_equality_residual'], residual)
        a['max_normalized_violation'] = max(a['max_normalized_violation'], norm)
        require(norm <= TOL, family + ': equality violation ' + repr(residual))

    def le(self, family, lhs, rhs, allowed=False, label=None):
        require(math.isfinite(lhs) and math.isfinite(rhs), family + ': nonfinite inequality')
        a = self.row(family)
        slack = rhs - lhs
        norm = slack / max(1.0, abs(lhs), abs(rhs))
        a['count'] += 1
        for name, value in (('minimum_raw_inequality_slack', slack), ('minimum_normalized_inequality_slack', norm)):
            a[name] = value if a[name] is None else min(a[name], value)
        a['active_inequality_count'] += int(abs(norm) <= TOL)
        a['max_normalized_violation'] = max(a['max_normalized_violation'], max(0.0, -norm))
        if norm < -TOL and allowed:
            self.allowed_rating_violations.append({'row': label, 'raw_violation': -slack, 'normalized_violation': -norm})
        else:
            require(norm >= -TOL, family + ': inequality violation ' + repr(-slack))

    def bounds(self, family, value, lower, upper):
        self.le(family, lower, value)
        self.le(family, value, upper)


def verify_witness(data, w, allow_rating=None, prechecked_case=None):
    d, r = data['derived'], data['raw']
    s, check = d['sets'], Checks()
    require(set(w['contingencies']) == set(s['K']), 'Witness scenario coverage')
    require(set(w['cost']) == set(s['G']), 'Witness cost coverage')
    lower_bound = 0.0
    for g, cost in w['cost'].items():
        gd, weights = d['generators'][g], cost['weights']
        require(len(weights) == len(gd['p_samples']), 'Cost weight dimension')
        for a in weights:
            check.le('cost_weight_domains', 0, a)
        check.eq('cost_simplex', sum(weights), 1)
        check.eq('cost_interpolation', sum(x * a for x, a in zip(gd['p_samples'], weights)), w['base']['p'][g])
        check.eq('cost_interpolation', sum(y * a for y, a in zip(gd['c_samples'], weights)), cost['c'])
        lower_bound += min(gd['c_samples'])
    balance_records = []
    for k, st in [(None, w['base'])] + list(w['contingencies'].items()):
        case = 'base' if k is None else k
        if prechecked_case is not None and case != prechecked_case:
            # In the constructive perturbation all other state objects are shared with
            # the already fully checked original witness. Bounds, primary data and base
            # response quantities are unchanged. The global objective is checked below.
            continue
        gs = s['G'] if k is None else s['G_k'][k]
        for field in ('v', 'theta', 'b', 'bus_slacks'):
            require(set(st[field]) == set(s['I']), 'Witness bus coverage: ' + field)
        for field in ('p', 'q'):
            require(set(st[field]) == set(s['G_primitive']), 'Witness generator coverage')
        outgoing = {i: [0.0, 0.0] for i in s['I']}
        cp = 0.0
        for i in s['I']:
            bd = d['buses'][i]
            prefix = 'v_' if k is None else 'v_k_'
            check.bounds('voltage_bounds', st['v'][i], bd[prefix + 'lower'], bd[prefix + 'upper'])
            check.bounds('shunt_bounds', st['b'][i], bd['b_CS_lower'], bd['b_CS_upper'])
            # Check the exact representatives and defining products used by build().
            co, si = math.cos(st['theta'][i]), math.sin(st['theta'][i])
            check.eq('backend_unit_circle', co * co + si * si, 1)
            vr, vi = st['v'][i] * co, st['v'][i] * si
            check.eq('backend_voltage_square', vr * vr + vi * vi, st['v'][i] ** 2)
        if k is None:
            check.eq('base_reference_angle', st['theta'][str(data['system']['reference_bus'])], 0)
        for g in s['G_primitive']:
            gd = d['generators'][g]
            for x in ('p', 'q'):
                if g in gs:
                    check.bounds('generator_bounds', st[x][g], gd[x + '_lower'], gd[x + '_upper'])
                else:
                    check.eq('outaged_generation_zero', st[x][g], 0)
            if k is not None and g in gs:
                if g in s['G_k_P'][k]:
                    residuals = [('active_response', st['p'][g], gd['p_lower'], gd['p_upper'],
                                  w['base']['p'][g] + gd['alpha'] * st['Delta'] - st['p'][g])]
                else:
                    check.eq('nonparticipating_response', st['p'][g], w['base']['p'][g])
                    residuals = []
                i = str(r['generators'][g]['I'])
                residuals.append(('reactive_response', st['q'][g], gd['q_lower'], gd['q_upper'],
                                  w['base']['v'][i] - st['v'][i]))
                for name, x, lo, hi, res in residuals:
                    left = x - lo >= -TOL and res <= TOL and abs((x - lo) * res) <= TOL
                    right = x - hi <= TOL and res >= -TOL and abs((x - hi) * res) <= TOL
                    require(left or right, 'Original signed response disjunction violated')
                    check.eq(name + '_original_union_boolean', int(left or right), 1)
                    check.le(name + '_quadratic_lowering', 0, (x - lo) * res)
                    check.le(name + '_quadratic_lowering', 0, (x - hi) * res)
        for typ, family, setname in (('line', 'lines', 'E'), ('transformer', 'transformers', 'F')):
            active = s[setname] if k is None else s[setname + '_k'][k]
            require(set(st['flow'][typ]) == set(active), 'Incorrect retained flow scope')
            require(set(st['branch_slacks'][typ]) == set(s[setname]), 'Incorrect all-branch slack scope')
            for key in s[setname]:
                entry = st['branch_slacks'][typ][key]
                cap = d['penalty_caps'][typ][key] if k is None else d['penalty_caps'][typ + '_k'][k][key]
                check_slack(check, entry, cap, 'branch')
                if key not in active:
                    continue
                cp += sum(a * b for a, b in zip(entry['segments'], d['penalty_prices']['S']))
                rec, fl = r[family][key], st['flow'][typ][key]
                expected = ac_flow(rec, typ, st['v'], st['theta'], complex_check=True)
                require(set(fl) == {'po', 'qo', 'pd', 'qd'}, 'Flow dimension')
                for x in expected:
                    check.eq('AC_' + typ + '_flows', fl[x], expected[x])
                coeff = d[family][key]
                name = ('R_' if typ == 'line' else 's_') + ('upper' if k is None else 'k_upper')
                for end, field in (('o', 'I'), ('d', 'J')):
                    i = str(rec[field])
                    rhs = coeff[name] * (st['v'][i] if typ == 'line' else 1) + entry['aggregate']
                    check.le('rating_rhs_nonnegative', 0, rhs)
                    allowed = allow_rating == (case, typ, key)
                    check.le('squared_' + typ + '_ratings', fl['p' + end] ** 2 + fl['q' + end] ** 2,
                             rhs ** 2, allowed, [case, typ, key, end])
                    for ix, x in enumerate('pq'):
                        outgoing[i][ix] += fl[x + end]
        absolute_p, deficit_p = 0.0, 0.0
        for i in s['I']:
            bd = d['buses'][i]
            require(set(st['bus_slacks'][i]) == set(SIGNS), 'Bus slack dimension')
            busgens = [g for g in gs if str(r['generators'][g]['I']) == i]
            rp = sum(st['p'][g] for g in busgens) - bd['p_load'] - bd['G_FS'] * st['v'][i] ** 2 - outgoing[i][0]
            rq = sum(st['q'][g] for g in busgens) - bd['q_load'] + (bd['B_FS'] + st['b'][i]) * st['v'][i] ** 2 - outgoing[i][1]
            for x in SIGNS:
                entry = st['bus_slacks'][i][x]
                cap = d['penalty_caps']['bus'][i][x] if k is None else d['penalty_caps']['bus_k'][k][i][x]
                check_slack(check, entry, cap, 'bus')
                cp += sum(a * b for a, b in zip(entry['segments'], d['penalty_prices'][x[0]]))
            for x, res in (('P', rp), ('Q', rq)):
                check.eq('bus_balance_' + x, res, st['bus_slacks'][i][x + '+']['aggregate'] - st['bus_slacks'][i][x + '-']['aggregate'])
            absolute_p += abs(rp)
            deficit_p += max(0, -rp)
        check.le('penalty_nonnegative', 0, st['c_sigma'])
        check.eq('penalty_cost_definition', st['c_sigma'], cp)
        balance_records.append({'case': case, 'absolute_active_imbalance_pu': absolute_p,
                                'negative_active_imbalance_pu': deficit_p,
                                'active_generation_pu': sum(st['p'].values())})
    expected_obj = sum(x['c'] for x in w['cost'].values()) + .5 * w['base']['c_sigma'] + .5 / len(s['K']) * sum(st['c_sigma'] for st in w['contingencies'].values())
    check.eq('objective_evaluation', w['objective'], expected_obj)
    check.le('objective_lower_bound', lower_bound, w['objective'])
    finite_tree(w)
    return {'families': check.stats, 'balance_activity_by_case': balance_records,
            'allowed_rating_violations': check.allowed_rating_violations,
            'objective_lower_bound': lower_bound, 'witness_objective': w['objective']}


def check_slack(check, entry, cap, family):
    require(set(entry) == {'aggregate', 'segments'} and len(entry['segments']) == 3, 'Slack shape')
    check.le(family + '_aggregate_domain', 0, entry['aggregate'])
    check.eq(family + '_slack_aggregation', entry['aggregate'], sum(entry['segments']))
    for value, upper in zip(entry['segments'], cap):
        check.le(family + '_segment_domains', 0, value)
        if upper != '+inf':
            check.le(family + '_segment_domains', value, upper)


def validate_final_data(data, plan):
    r, d, sb = data['raw'], data['derived'], data['system']['sbase']
    finite_tree(data)
    require(sb > 0, 'Positive system base required')
    require(data['penalty']['delta'] == .5 and data['penalty']['segments'] == [1, 2, 3], 'Fixed penalty specialization changed')
    require(d == materialize(data), 'Materialized data differ from raw-data construction')
    require(len(r['loads']) > 0 and all(z['PL'] > 0 and z['QL'] > 0 for z in r['loads']), 'Nonempty positive load required')
    require(set(r['inl']) == set(r['generators']) == set(r['cost']['dispatch']), 'Active cost/INL scope')
    for i, b in r['buses'].items():
        require(str(int(i)) == i and 1 <= int(i) <= 999997, 'Bus identifier')
        require(b['AREA'] > 0 and b['BASKV'] > 0, 'Bus base or area')
        require(0 <= b['NVLO'] <= b['NVHI'] and 0 <= b['EVLO'] <= b['EVHI'], 'Voltage intervals')
    circuits = set()
    for typ, family in (('line', 'lines'), ('transformer', 'transformers')):
        for key, rec in r[family].items():
            require(key == compact([rec['I'], rec['J'], rec['CKT']]), 'Branch key')
            require(str(rec['I']) in r['buses'] and str(rec['J']) in r['buses'] and rec['I'] != rec['J'], 'Branch endpoints')
            token = (min(rec['I'], rec['J']), max(rec['I'], rec['J']), rec['CKT'])
            require(token not in circuits, 'Duplicate branch circuit')
            circuits.add(token)
            if typ == 'line':
                require(rec['X'] != 0 and rec['R'] ** 2 + rec['X'] ** 2 > 0, 'Line impedance')
                require(r['buses'][str(rec['I'])]['BASKV'] == r['buses'][str(rec['J'])]['BASKV'], 'Line voltage bases')
                require(0 < rec['RATEA'] < rec['RATEC'], 'Line ratings')
            else:
                require(rec['R12'] ** 2 + rec['X12'] ** 2 > 0, 'Transformer impedance')
                require(rec['WINDV1'] > 0 and rec['WINDV2'] > 0 and -180 < rec['ANG1'] <= 180, 'Transformer tap or angle')
                require(0 < rec['RATA1'] < rec['RATC1'], 'Transformer ratings')
    for g, rec in r['generators'].items():
        require(g == compact([rec['I'], rec['ID']]), 'Generator identity')
        require(rec['PB'] < rec['PT'] and rec['QB'] < rec['QT'], 'Generator intervals')
        require(r['inl'][g]['R'] > 0, 'Positive chosen participation')
    for rec in r['cost']['cost_tables'].values():
        xs, ys = rec['X'], rec['Y']
        require(rec['NPAIRS'] == len(xs) == len(ys) == 3, 'Cost shape')
        require(all(a < b for a, b in zip(xs, xs[1:])), 'Distinct increasing cost abscissae')
        slopes = [(Fraction(y2) - Fraction(y1)) / (Fraction(x2) - Fraction(x1)) for x1, x2, y1, y2 in zip(xs, xs[1:], ys, ys[1:])]
        require(0 < slopes[0] < slopes[1], 'Strictly convex chosen cost samples')
    for rec in r['switched_shunts'].values():
        require(len(rec['N']) == len(rec['B']) == 8, 'Shunt shape')
        require(all(type(n) is int and n >= 0 for n in rec['N']), 'Shunt counts')
        require(rec['N'][0] * rec['B'][0] < 0 < rec['N'][1] * rec['B'][1], 'Chosen shunt prefix')
        require(all(n * b == 0 for n, b in zip(rec['N'][2:], rec['B'][2:])), 'Chosen trailing zero blocks')
    expected_outages = {(typ, key) for typ, fam in (('line', 'lines'), ('transformer', 'transformers'), ('generator', 'generators')) for key in r[fam]}
    actual_outages = {(ev['type'], ev['equipment']) for ev in r['contingencies'].values()}
    require(actual_outages == expected_outages and len(actual_outages) == len(r['contingencies']), 'All individual outages must be retained exactly once')
    s = d['sets']
    for k in [None] + s['K']:
        adjacency = {i: set() for i in s['I']}
        for fam, sk in (('lines', 'E'), ('transformers', 'F')):
            keys = s[sk] if k is None else s[sk + '_k'][k]
            for key in keys:
                rec = r[fam][key]
                i, j = str(rec['I']), str(rec['J'])
                adjacency[i].add(j)
                adjacency[j].add(i)
        seen, stack = set(), [s['I'][0]]
        while stack:
            i = stack.pop()
            if i not in seen:
                seen.add(i)
                stack.extend(adjacency[i] - seen)
        require(len(seen) == len(s['I']), 'Selected ring topology lost connectivity')
    counts = plan['dimensions']
    require(len(s['I']) == counts['B'] and len(s['K']) == counts['K'], 'Planned dimensions mismatch')
    require(len(s['E']) + len(s['F']) + sum(len(s['E_k'][k]) + len(s['F_k'][k]) for k in s['K']) == counts['T'], 'Branch-block recurrence mismatch')
    require(sum(len(s['G_k_P'][k]) for k in s['K']) == counts['P'], 'Response count mismatch')


def nonredundancy_checks(data, witness):
    """Construct alternatives, violating only the selected rating family.

    Angles are free states. Keep all generator decisions, voltages, shunts and
    response scales fixed; change one nonreference angle in one case. Recompute
    AC flows, bus slacks, other rating slacks, and all cost definitions. Set only
    the selected branch's rating slack to zero. Thus the test is for the soft
    rating rows, not a claim that a rating is a hard network transfer limit.
    """
    records = []
    s = data['derived']['sets']
    for typ, family, setname in (('line', 'lines', 'E'), ('transformer', 'transformers', 'F')):
        for key in s[setname]:
            rec = data['raw'][family][key]
            changed_bus = str(rec['J'] if rec['J'] != data['system']['reference_bus'] else rec['I'])
            surviving_k = next(k for k in s['K'] if key in s[setname + '_k'][k])
            for k in (None, surviving_k):
                alt = dict(witness,contingencies=dict(witness['contingencies']))
                old = alt['base'] if k is None else alt['contingencies'][k]
                core = {field: copy.deepcopy(old[field]) for field in ('v', 'theta', 'b', 'p', 'q', 'Delta')}
                core['theta'][changed_bus] += .35
                st = complete_case(data, core, k)
                entry = st['branch_slacks'][typ][key]
                removed_cost = sum(a * b for a, b in zip(entry['segments'], data['derived']['penalty_prices']['S']))
                require(entry['aggregate'] > .05, 'Alternative did not stress selected rating')
                st['branch_slacks'][typ][key] = {'aggregate': 0.0, 'segments': [0.0, 0.0, 0.0]}
                st['c_sigma'] -= removed_cost
                if k is None:
                    alt['base'] = st
                else:
                    alt['contingencies'][k] = st
                update_objective(data, alt)
                case = 'base' if k is None else k
                report = verify_witness(data, alt, allow_rating=(case, typ, key), prechecked_case=case)
                require(report['allowed_rating_violations'], 'No constructive rating violation')
                records.append({'type': typ, 'equipment': key, 'rating': 'normal' if k is None else 'emergency',
                                'case': case, 'changed_bus': changed_bus, 'angle_increment_radians': .35,
                                'selected_branch_slack': 0.0,
                                'violated_endpoint_rows': report['allowed_rating_violations'],
                                'other_constraints_checked_numerically': True})
    return records


def statistics(values):
    values = list(values)
    return {'count': len(values), 'minimum': min(values), 'maximum': max(values),
            'nonzero_count': sum(x != 0 for x in values), 'distinct_count': len(set(values))}


def construct(m, size, index, seed, source_hash):
    rng = random.Random(seed)
    data = make_primary(m, rng)
    plan = planning(m,sum(map(len,responders(data).values())))
    frozen = frozen_part(data)
    frozen_hash = digest(frozen)
    # Non-bound primary data are frozen before solving any witness equations.
    core = reference_core(data)
    witness_before_bounds_hash = digest({key:core[key] for key in ('base','contingencies')})
    require(digest(frozen_part(data)) == frozen_hash, 'Primary data changed during scenario root construction')
    rating_trace = calibrate_ratings(data, core, rng)
    require(digest(frozen_part(data)) == frozen_hash, 'Frozen primary data changed during calibration')
    data['derived'] = materialize(data)
    validate_final_data(data, plan)
    witness = assemble_witness(data, core)
    report = verify_witness(data, witness)
    require(report['witness_objective'] > report['objective_lower_bound'] > 0, 'Degenerate objective')
    loads = sum(b['p_load'] for b in data['derived']['buses'].values())
    require(report['balance_activity_by_case'][0]['absolute_active_imbalance_pu'] < 1e-10, 'Base workload not balanced')
    min_supply = min(x['active_generation_pu'] / loads for x in report['balance_activity_by_case'])
    require(min_supply >= 1-1e-8, 'Full load must be supplied in every case')
    require(max(x['absolute_active_imbalance_pu'] for x in report['balance_activity_by_case']) < 1e-8, 'No contingency imbalance-slack witness is allowed')
    require(max(st['c_sigma'] for st in [witness['base']]+list(witness['contingencies'].values())) < 1e-3, 'Witness must not rely on penalized violations')
    alternatives = nonredundancy_checks(data, witness)
    require(digest(frozen_part(data)) == frozen_hash, 'Frozen data changed during witness testing')
    witness_bytes = byte_count(witness)
    require(witness_bytes <= WITNESS_BUDGET, 'Witness serialization budget exceeded')
    raw = data['raw']
    validation = {
        'explicit_feasible_witness_constructed': True,
        'explicit_feasible_witness_numerically_checked': True,
        'checking_tolerance': {'normalized': TOL, 'normalization': 'max(1, absolute lhs, absolute rhs)'},
        'finite_objective_and_boundedness_argument_checked': True,
        'boundedness_evidence': {
            'finite_lower_bound': report['objective_lower_bound'], 'finite_feasible_upper_bound': witness['objective'],
            'argument': 'Each generator cost is a convex combination of finite samples; penalty prices and all objective weights are positive. Sum of minimum cost samples is a finite global lower bound. Checked witness gives a finite upper bound.',
            'bounded_feasible_region_claimed': False,
            'unbounded_directions_note': 'Angles, response scales and some slack directions need not be bounded; this is not objective unboundedness.'},
        'planning': plan,
        'numeric_statistics': {
            'positive_load_MW': statistics(z['PL'] for z in raw['loads']),
            'reactive_load_MVar': statistics(z['QL'] for z in raw['loads']),
            'line_reactance_pu': statistics(z['X'] for z in raw['lines'].values()),
            'line_resistance_pu': statistics(z['R'] for z in raw['lines'].values()),
            'normal_line_rating_physical': statistics(z['RATEA'] for z in raw['lines'].values()),
            'minimum_generator_outage_AGC_scale': min(core['contingencies'][k]['Delta'] for k,e in raw['contingencies'].items() if e['type']=='generator'),
            'maximum_case_penalty': max(st['c_sigma'] for st in [witness['base']]+list(witness['contingencies'].values())),
            'participation': statistics(z['R'] for z in raw['inl'].values()),
            'generation_cost_samples': statistics(y for z in raw['cost']['cost_tables'].values() for y in z['Y']),
            'minimum_reference_generation_to_demand_ratio': min_supply,
            'scaling_note': 'Voltages near one, ordinary positive per-unit impedances and sub-unit branch witness flows. Fixed official third-segment penalty price is 1e6 in physical units (1e8 per unit at this base); it is deliberately not rescaled or replaced.'},
        'constraint_checks': report,
        'derived_data_check': 'All materialized families recomputed from final raw data; equality checked before and after serialization.',
        'topology_check': 'Distinct endpoints and circuit identities; connected ring plus transformer, connected after every supplied single outage; all 2m+1 outages retained.',
        'witness_bytes': witness_bytes,
        'witness': witness,
        'quality_contract': {
            'version': 2,
            'selected_core': 'Full joint SCACOPF (2.8), squared ratings, original signed complementarity unions; exact supplied-solver lowering retained.',
            'generator_source_sha256': source_hash,
            'construction_stages': [{'stage':1,'name':'freeze_non_bound_primary_data','sha256':frozen_hash},{'stage':2,'name':'construct_full_scenario_AC_witness_before_bounds','sha256':witness_before_bounds_hash},{'stage':3,'name':'calibrate_only_declared_bounds_from_all_scenario_workloads'},{'stage':4,'name':'independent_original_row_and_quality_verification_required'}],
            'pre_bound_witness_sha256': witness_before_bounds_hash,
            'scenario_root_iterations': core['construction_iterations'],
            'frozen_data_sha256': frozen_hash,
            'frozen_hash_encoding': 'SHA256 of sorted compact ASCII JSON frozen_part: exclude only declared voltage/generator/shunt/thermal bounds; retain all demands, electrical parameters, costs, participation, labels and outage records.',
            'partition': {
                'immutable_source_fixed': ['penalty.delta','penalty.segments','penalty.table','derivation relationships'],
                'primitive_frozen_before_reference': 'system/topology/electrical parameters/load/fixed shunts/cost samples/participation/all labelled outages; hash checked before and after all construction stages',
                'adjustable_after_reference': ['bus voltage bounds','generator P/Q bounds','switched-shunt block magnitudes encoding continuous bounds','normal/emergency thermal ratings']},
            'assumptions': [
                'Synthetic lossy connected networks, not experimental replicas or additional model constraints.',
                'All non-bound primary data frozen first. Pure arithmetic damped Newton solves active AC balance equations for scenario angles and the AGC scale; no optimization API or objective minimization is called.',
                'Base and all contingency witnesses supply full fixed demand; surviving generators actually respond after generator outages; no material bus/rating slack is used.',
                'Voltage magnitudes are held at the same base setpoints for this witness, so original reactive-response conditions allow bounded Q redispatch. An outaged generator bus uses its continuous shunt to balance reactive demand; shunt capability is then set tightly from that witnessed workload.',
                'Normal and emergency ratings derive from their respective maximum terminal workload with 80-93 percent utilization and preserve emergency>=normal. Generator and shunt limits use 7-18 percent controlled margin.',
                'All physical and response decisions remain free in the solver; witness choices are not fixed constraints.',
            ],
            'adjustable_bound_trace': rating_trace,
            'constructive_nonredundancy': {
                'method': 'For every normal and emergency equipment rating, perturb a nonreference angle in one applicable case by 0.35 radians. Recompute exact flows, balance slack parts, all other branch slack parts, segments, and penalties. Set only the selected branch rating slack to zero. Check the full joint model allowing violations only at the selected rating endpoints.',
                'alternatives': alternatives},
        }
    }
    data['metadata'] = dict(instance_id=size + '_' + str(index).zfill(2), size=size,
                            scale=plan['physical_variables'], seed=seed, generator='code',
                            generation_validation=validation)
    # Streaming byte count avoids allocating an additional complete JSON string.
    validation['serialized_input_bytes'] = 0
    for _ in range(10):
        count = byte_count(data)
        if count == validation['serialized_input_bytes']:
            break
        validation['serialized_input_bytes'] = count
    require(byte_count(data) == validation['serialized_input_bytes'], 'Serialized byte-count fixed point failure')
    require(validation['serialized_input_bytes'] <= INPUT_BUDGET, 'Serialized input budget exceeded')
    return data


def responders(data):
    r=data["raw"]
    result={}
    for k,event in r["contingencies"].items():
        typ,key=event["type"],event["equipment"]
        rec=r[typ+"s"][key]
        areas={r["buses"][str(rec[f])]["AREA"] for f in ("I","J") if f in rec}
        result[k]=[g for g,v in r["generators"].items() if not (typ=="generator" and g==key) and r["buses"][str(v["I"])]["AREA"] in areas]
    return result


def generate(seed,scale="large"):
    data=construct({'small':6,'medium':9,'large':12}[scale],scale,1,seed,None)
    data.pop("metadata",None)
    return data,{}


PROBLEM = "P0439"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])

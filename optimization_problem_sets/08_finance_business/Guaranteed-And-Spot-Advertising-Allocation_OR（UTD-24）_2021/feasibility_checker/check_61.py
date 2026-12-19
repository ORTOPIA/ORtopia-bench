"""Complete ADP-2 row replay, with fresh source-defined risk/reach coefficients."""
import hashlib
import json
import math
from check_common import exact_keys, failure, number, numbers, source, start

SOURCE_SHA256 = 'ab0b5a47f73339339c14c772acd0019e0a9abe9f37a7011335a8c58c523caedf'
_COEFFICIENTS = {}


def check(data, result, source_path=None):
    audit = None
    try:
        audit = start(data, result)
        s = source(source_path, SOURCE_SHA256, __file__)
        prepared = numbers(data, decimal=True)
        d = s.validate_structure(prepared)
        key = hashlib.sha256(json.dumps(prepared, sort_keys=True, default=str).encode()).hexdigest()
        if key not in _COEFFICIENTS:
            from mpmath import mp
            coeff, _ = s.prepare_coefficients(d, mp)
            _COEFFICIENTS[key] = coeff
        p = _COEFFICIENTS[key]
        z = result['variables']
        if z.get('encoding')=='contract_group_default_assignments':
            reps=z['representatives'];exact_keys(reps,d['J'],'full guaranteed customer identification')
            z=dict(z['values'])
            for family in ('h_d_j','h_r_j','p_vj','m_d_vj','m_r_vj'):
                original=z[family]
                z[family]={j:original[reps[j]] for j in d['J']}
        exact_keys(z, ['x','h_w','m_vw','p_vw','h_d_j','h_r_j','p_vj','m_d_vj','m_r_vj'], 'ADP-2 families')
        for family in ('h_w','m_vw','p_vw'):
            exact_keys(z[family], d['W'], family)
        for family in ('h_d_j','h_r_j','p_vj','m_d_vj','m_r_vj'):
            exact_keys(z[family], d['J'], family)
        x = number(z['x'])
        for w in d['W']:
            for family in ('p_vw','m_vw'):
                exact_keys(z[family][w], d['tw'][w], family)
            number(z['h_w'][w])
            for v in d['tw'][w]:
                pv, mv = number(z['p_vw'][w][v]), number(z['m_vw'][w][v])
                audit.ge('p_vw_lower', pv); audit.row('p_vw_upper', pv, 1)
                audit.ge('m_vw_lower', mv)
                audit.row('eq13_revenue_auxiliary', mv, p['revenue_width'][w][v]*pv)
            audit.row('eq12_revenue', number(z['h_w'][w])-math.fsum(z['m_vw'][w].values()),
                      math.fsum(p['revenue_low'][w][v]*number(z['p_vw'][w][v]) for v in d['tw'][w]))
            audit.row('eq14_budget', z['h_w'][w], p['B'][w])
        for j in d['J']:
            hd, hr = number(z['h_d_j'][j]), number(z['h_r_j'][j])
            audit.ge('h_d_lower', hd); audit.ge('h_r_lower', hr)
            for family in ('p_vj','m_d_vj','m_r_vj'):
                exact_keys(z[family][j], d['tj'][j], family)
            for v in d['tj'][j]:
                pv, md, mr = (number(z[f][j][v]) for f in ('p_vj','m_d_vj','m_r_vj'))
                audit.ge('p_vj_lower', pv); audit.row('p_vj_upper', pv, 1)
                audit.ge('m_d_lower', md)
                audit.ge('eq16_delivery_auxiliary', hd+md, p['delivery_width'][v]*pv)
                for k in range(d['L']-1):
                    audit.row('eq18_reach_low_piece', -hr+mr,
                              p['reach_low_slope'][v][k]*pv+p['reach_low_intercept'][v][k])
                    audit.row('eq19_reach_mean_piece', mr,
                              p['reach_mean_slope'][v][k]*pv+p['reach_mean_intercept'][v][k])
            audit.ge('eq15_delivery', math.fsum(p['delivery_mean'][v]*number(z['p_vj'][j][v])-
                      number(z['m_d_vj'][j][v]) for v in d['tj'][j])-p['Gd'][j]*hd, p['D'][j])
            audit.ge('eq17_reach', -p['Gr'][j]*hr+math.fsum(z['m_r_vj'][j].values()), p['R'][j])
        for v in d['V']:
            audit.ge('eq11_segment_revenue', x, math.fsum(z['m_vw'][w][v] for w in d['wv'][v]))
            audit.row('eq20_segment_allocation', math.fsum(z['p_vj'][j][v] for j in d['jv'][v])+
                      math.fsum(z['p_vw'][w][v] for w in d['wv'][v]), 1)
        audit.objective = -p['G']*x+math.fsum(z['h_w'].values())
        return audit.finish(result, {'source_sha256': SOURCE_SHA256,
            'risk_and_reach_coefficients_recomputed_from_input': True,
            'all_piece_indices_retained': d['L']-1,
            'unconstrained_signs_preserved': ['x','h_w','m_r_vj']})
    except Exception as exc:
        return failure(exc, audit)

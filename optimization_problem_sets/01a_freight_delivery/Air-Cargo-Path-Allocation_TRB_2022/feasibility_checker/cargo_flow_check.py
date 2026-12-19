"""Evaluate cargo allocations against the selected flight-path model."""
import math


def check_canonical(data, candidate):
    if len(data['test_cases'])!=1 or len(candidate.get('cases',()))!=1:
        return None
    case=data['test_cases'][0];result=candidate['cases'][0];d=case['model_data']
    if result.get('case_id')!=case['case_id'] or not {'allocation','unserved_by_order','objective'}<=result.keys():
        return None
    routes,unserved=result['allocation'],result['unserved_by_order']
    if not isinstance(routes,dict) or not isinstance(unserved,dict):
        return None
    if set(unserved)!=set(d['B']) or d.get('default_missing_path_cost_rule')!='q_b+c_b+10000':
        return None
    if any(',' in x for x in d['B']) or any(',' in x for x in d['P']):
        return None
    expected_legs={p:[] for p in d['P']}
    for leg,paths in d['P_i'].items():
        for path in paths:
            expected_legs[path].append(leg)
    if any(set(legs)!=set(d['path_legs'][p]) for p,legs in expected_legs.items()):
        raise ValueError("Flight and path incidence disagree")
    delivered=dict.fromkeys(d['B'],0.); loads=dict.fromkeys(d['L'],0.); objective=0.;violation=0.
    for name,value in routes.items():
        if ',' not in name or name.count(',')!=1:
            return None
        b,p=name.split(',')
        if b not in delivered or p not in expected_legs:
            return dict(passed=False,complete_for_selected_tex=True,reason='Extraneous cargo decision index')
        if type(value) not in (int,float) or not math.isfinite(value):
            raise ValueError('Invalid cargo decision')
        violation=max(violation,-value,abs(value-round(value)))
        delivered[b]+=value
        for leg in expected_legs[p]:loads[leg]+=value
        price=d['c_bp'][b].get(p,d['q_b'][b]+d['c_b'][b]+10000)
        objective+=(d['q_b'][b]-price)*value
    for b,value in unserved.items():
        if type(value) not in (int,float) or not math.isfinite(value):
            raise ValueError('Invalid unserved quantity')
        violation=max(violation,-value,abs(value-round(value)),abs(d['D_b'][b]-value-delivered[b]))
        objective-=d['c_b'][b]*value
    for leg,load in loads.items():violation=max(violation,load-d['Cap_i'][leg])
    reported=[result['objective']]
    for key in ('objective', 'objective_value'):
        if candidate.get(key) is not None:
            reported.append(candidate[key])
    obj_ok=all(type(value) in (float,int) and math.isfinite(value)
               and math.isclose(objective,value,rel_tol=1e-8,abs_tol=1e-6) for value in reported)
    return dict(passed=violation<=1e-5 and obj_ok,complete_for_selected_tex=True,
                rows_checked=len(delivered)+len(loads),submitted_shipments=len(routes),omitted_shipments=0.0,
                objective_recomputed=objective,objective_consistent=obj_ok,max_violation=violation)

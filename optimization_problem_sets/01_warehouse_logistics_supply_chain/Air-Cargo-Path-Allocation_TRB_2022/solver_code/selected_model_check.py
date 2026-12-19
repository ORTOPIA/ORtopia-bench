"""Complete cargo-allocation equations, with explicit zero lift of absent paths.
Z+ denotes nonnegative integers: source PDF p.7 / printed p.334 Table 5 explicitly allows z_bp=0; current original description also states nonnegative integers.
"""
import math

def check_cargo(d, allocation, unserved, objective, tolerance=1e-5):
    errors=[];peak=0.;checks=0
    def test(name,v):
        nonlocal peak,checks
        checks+=1
        if not math.isfinite(v):errors.append({"group":name,"violation":"nonfinite"});return
        peak=max(peak,v)
        if v>tolerance:errors.append({"group":name,"violation":v})
    if set(unserved)!=set(d['B']):return {"passed":False,"errors":["unserved decision missing or extraneous"]}
    expected={(b,p) for b in d['B'] for p,c in d['c_bp'][b].items() if c<=d['q_b'][b]+d['c_b'][b]}
    if set(allocation)!=expected:return {"passed":False,"errors":["retained allocation decision missing or extraneous"]}
    totals={b:0. for b in d['B']};loads={i:0. for i in d['L']};value=0.
    for (b,p),z in allocation.items():
        if b not in totals or p not in d['P']:return {"passed":False,"errors":["extraneous allocation index"]}
        if not isinstance(z,(int,float)) or not math.isfinite(z):return {"passed":False,"errors":["nonfinite allocation"]}
        test('z_nonnegative_integer',max(0.,-z,abs(z-round(z))));totals[b]+=z
        for i in d['L']:
            if p in d['P_i'][i]:loads[i]+=z
        cost=d['c_bp'][b].get(p,d['q_b'][b]+d['c_b'][b]+10000)
        value+=(d['q_b'][b]-cost)*z
    for b in d['B']:
        v=unserved[b]
        if not isinstance(v,(int,float)) or not math.isfinite(v):return {"passed":False,"errors":["nonfinite unserved"]}
        test('v_nonnegative_integer',max(0.,-v,abs(v-round(v))));test('demand',abs(totals[b]+v-d['D_b'][b]));value-=d['c_b'][b]*v
    for i in d['L']:test('leg_capacity',max(0.,loads[i]-d['Cap_i'][i]))
    test('objective',abs(value-objective))
    return {"passed":not errors,"complete_for_selected_equations":True,"domain_interpretation":"Z+ means nonnegative integers: source PDF p.7 (printed p.334), Table 5 explicitly permits z_bp=0; original description says nonnegative integers", "max_violation":peak,"errors":errors,"checked":checks,"original_z_domains_covered":len(d['B'])*len(d['P']),"implicit_zero_variables":len(d['B'])*len(d['P'])-len(allocation),"objective_recomputed":value}

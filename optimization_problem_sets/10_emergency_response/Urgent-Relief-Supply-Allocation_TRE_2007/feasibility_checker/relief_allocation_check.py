"""Replay all demand, supply, truck capacity and normalized objective terms for P0310."""
import math


def check_canonical(data, candidate):
    alternatives=[candidate[k] for k in ("variables","decision_values") if k in candidate]
    if len(alternatives)!=1 or not isinstance(alternatives[0],dict):
        return None
    values=alternatives[0]
    hubs, items, groups=data['M'], data['L'], data['groups']
    n=sum(map(len,groups.values()))
    if len(values)!=len(hubs)*n*len(items):return None
    supplied={h:dict.fromkeys(items,0.) for h in hubs}
    weight=sum(data['Omega'].values())
    violation=0.;obj=0.
    for group,areas in groups.items():
        demand=sent=cost=0.
        for area in areas:
            elapsed=data['u'][area]
            for j in items:
                amount=0.
                for h in hubs:
                    try:v=values[f'X[{h},{area},{j}]']
                    except KeyError:return None
                    if type(v) not in (int,float) or not math.isfinite(v):raise ValueError("Expected finite shipment quantity")
                    violation=max(violation,-v);supplied[h][j]+=v;amount+=v
                    cost+=v*(data['CS'][h][j]*elapsed+data['CT'][h][area][j])
                requirement=data['D'][area][j];demand+=requirement;sent+=amount
                violation=max(violation,amount-requirement)
        if demand:
            z=data['normalization'][group]
            f1=(sent/demand-z['F1_min'])/(z['F1_max']-z['F1_min'])
            f2=(cost-z['F2_min'])/(z['F2_max']-z['F2_min'])
            obj+=data['Omega'][group]/weight*(data['omega_r']*f1-data['omega_c']*f2)
    for h,row in supplied.items():
        cap=sum(data['UNL'][v]*data['NV'][h][v] for v in data['V'])
        violation=max(violation,sum(data['UNV'][j]*v for j,v in row.items())-cap)
        for j,v in row.items():violation=max(violation,v-data['Q'][h][j])
    claimed=candidate.get('objective_value',candidate.get('objective'))
    consistent=claimed is None or math.isclose(obj,float(claimed),rel_tol=1e-8,abs_tol=1e-6)
    return dict(passed=violation<=1e-5 and consistent,complete_for_selected_tex=True,variables_checked=len(values),
                linear_rows_checked=n*len(items)+len(hubs)*(len(items)+1),max_violation=violation,
                objective_recomputed=obj,objective_consistent=consistent)

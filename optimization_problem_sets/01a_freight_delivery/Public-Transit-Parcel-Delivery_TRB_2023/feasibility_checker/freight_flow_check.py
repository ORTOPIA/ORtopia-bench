"""Independent direct replay of parcel demand, opening, line and station capacities."""
import math


def check_canonical(data, candidate):
    vectors = [candidate[k] for k in ("variables", "decision_values") if k in candidate]
    if len(vectors)!=1 or not isinstance(vectors[0],dict):
        return None
    values=vectors[0]
    stations,lines,fleets,orders=(data[k] for k in ("stations","lines","fleets","commodities"))
    counted=0
    worst=0.
    def take(name,binary=False):
        nonlocal counted,worst
        v=values[name]
        if type(v) not in (float,int) or not math.isfinite(v):raise ValueError("Invalid numerical decision value")
        counted+=1
        worst=max(worst,-v,abs(v-round(v)),v-1 if binary else 0)
        return v
    def limit(lhs,rhs):
        nonlocal worst
        worst=max(worst,lhs-rhs)
    try:
        x,y,z=[{a["id"]:take(f"{key}[{a['id']}]",True) for a in items}
               for key,items in (("x",stations),("y",lines),("z",fleets))]
        cost=sum(a["cost"]*d[a['id']] for items,d in ((stations,x),(lines,y),(fleets,z)) for a in items)
        limit(cost,data['budget'])
        for dec,name in ((x,'max_stations'),(y,'max_lines'),(z,'max_fleets')):
            limit(sum(dec.values()),data[name])
        paths={}
        for l in lines:
            lid=l['id'];limit(y[lid],z[l['required_fleet']])
            for f in ('in_stations','out_stations'):limit(y[lid],sum(x[t] for t in l[f]))
            for a in l['in_stations']:
                for b in l['out_stations']:paths.setdefault((a,b),[]).append(lid)
        for s in stations:limit(x[s['id']],sum(y[l['id']] for l in lines if s['id'] in l['stations']))
        for f in fleets:limit(z[f['id']],sum(y[l['id']] for l in lines if f['id']==l['required_fleet']))
        flows={j:0 for j in y};throughput={j:0 for j in x};obj=0
        for order in orders:
            k=order['id']; stations_for=data['commodity_station_mapping'][k]; served=0
            for a in stations_for['in_stations']:
                for b in stations_for['out_stations']:
                    for l in paths.get((a,b),()):
                        val=take(f'w[{k},{l},{a},{b}]');served+=val;flows[l]+=val
                        throughput[a]+=val;throughput[b]+=val
            limit(served,order['demand']);obj+=served
        for l in lines:limit(flows[l['id']],l['capacity']*y[l['id']])
        for s in stations:limit(throughput[s['id']],s['capacity']*x[s['id']])
    except KeyError:
        return None
    if counted!=len(values):return None
    claimed=candidate.get('objective_value',candidate.get('objective'))
    objective_ok=claimed is None or math.isclose(obj,float(claimed),rel_tol=1e-8,abs_tol=1e-6)
    return dict(passed=worst<=1e-5 and objective_ok,complete_for_selected_tex=True,max_violation=worst,
                variables_checked=counted,linear_rows_checked=4+4*len(lines)+2*len(stations)+len(fleets)+len(orders),
                objective_recomputed=obj,objective_consistent=objective_ok)

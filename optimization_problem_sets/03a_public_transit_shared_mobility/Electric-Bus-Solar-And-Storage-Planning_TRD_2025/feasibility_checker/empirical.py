"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'I011') != 'I011':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (FileNotFoundError) as exc:
        return {"passed": None, "category": "missing_artifact", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical decision constraints",
            "optimality_checked": False, "value": score}


from fractions import Fraction as Q
def evaluate(c,s):
    assert len(s["charger_count"])==len(s["PV_BES_kW_kWh"])==len(s["scenario_energy_W"])==len(c["leaves"])
    assert all(len(scenarios)==len(c["scenario_dates"]) for scenarios in s["scenario_energy_W"])
    assert all(s["routes"])
    t=c['trips'];n=len(t);H=c['H'];B=len(c['leaves']);K=len(c['charger_profile_kW']);W=len(c['scenario_dates']);assert H==1440 and B==3 and W==3
    lo,hi=c['lower_bus_Wh'],c['upper_bus_Wh'];tw=c['road_minutes'];dw=c['road_Wh']
    A={(i,j):t[j]['b']-t[i]['e']-tw[t[i]['dest']][t[j]['origin']] for i in range(n) for j in range(n)
       if i!=j and t[i]['e']+tw[t[i]['dest']][t[j]['origin']]<=t[j]['b']}
    Amins=sum(A.values());depot_minutes=sum(max(0,H-r['e']-tw[r['dest']][0]) for r in t)
    counts=s['charger_count'];power=s['charger_kW'];pidx=c['charger_profile_kW'].index(power)
    assert all(type(q)==int and 0<=q<=n and q*power<=c['site_charger_cap_kW'] for q in counts)
    occup=[[0]*H for _ in range(B)];demand=[[0]*H for _ in range(B)]
    seen=[];start_energy=end_energy=inter=0
    for path in s['routes']:
        for j,r in enumerate(path):
            i=r['trip'];seen.append(i);trip=t[i];qi=r['q_Wh'];assert lo<=qi<=hi
            e=dw[0][trip['origin']]
            if j==0:assert qi<=hi-e-trip['energy_Wh'];start_energy+=e
            events=r['minute_Wh'];assert all(type(m)==int and type(q)==int and q>0 for m,q in events)
            assert len(events)==len({m for m,_ in events})
            tot=sum(q for _,q in events)
            if j<len(path)-1:
                k=path[j+1]['trip'];nxt=t[k];b=trip['dest'];assert (i,k) in A and qi+tot<=hi
                dead=dw[b][nxt['origin']];inter+=dead
                assert path[j+1]['q_Wh']<=qi+tot-dead-nxt['energy_Wh'];first=trip['e']+tw[b][nxt['origin']];last=nxt['b']
            else:
                b=0;de=dw[trip['dest']][b];end_energy+=de;assert lo<=r['q_d_Wh']<=qi-de and r['q_d_Wh']+tot>=hi
                first=trip['e']+tw[trip['dest']][0];last=H
            for m,q in events:
                assert first<=m<last and 60*q<=min(power*1000,c['bus_charge_W'])
                occup[b][m]+=1;demand[b][m]+=q*60
    assert sorted(seen)==list(range(n))
    for b in range(B):assert max(occup[b])<=counts[b] and max(demand[b])<=counts[b]*power*1000
    assert all(Q(x)>=0 for x in c['tariff_microEUR_kWh'])
    asset=Q(len(s['routes'])*c['bus_EUR']+sum(counts)*c['charger_cost_EUR'][pidx])*Q(c['PVF'])
    nochargercost=asset;raw_grid=0;raw_nores=0;volts=[];report=[];kappa=Q(c['storage_efficiency'])
    for b,(pv,bat) in enumerate(s['PV_BES_kW_kWh']):
        assert 0<=pv<=c['cap_PV_kW'] and 0<=bat<=c['cap_BES_kWh'];leaf=c['leaves'][b];rr=Q(leaf['r_ohm']);xx=Q(leaf['x_ohm']);base=Q(leaf['base_kV'])
        asset+=Q(pv*c['solar_EUR_kWp']+bat*c['storage_EUR_kWh'])*Q(c['PVF'])
        for w in range(W):
            e=Q(500*bat);rows=s['scenario_energy_W'][b][w];by={r[0]:r[1:] for r in rows};assert len(by)==len(rows) and all(0<=k<H for k in by)
            charge_out=charge_in=direct=0;volt_min=Q(2);volt_max=Q(0);pmax=0
            for m in range(H):
                p,charge,discharge,g=by.get(m,(0,0,0,0));assert min(p,charge,discharge,g)>=0 and all(type(u)==int for u in [p,charge,discharge,g])
                rho=Q(c['solar_J_cm2_tenths'][w][m//10],600)*Q(c['PV_performance_ratio']);gen=p+charge
                assert gen<=1000*pv*rho and p+discharge+g>=demand[b][m] and g<=1000*c['grid_cap_kW']
                assert charge*discharge==0 and max(charge,discharge)<=500*bat
                e+=kappa*Q(charge,60)-Q(discharge,60)/kappa;assert 100*bat<=e<=900*bat
                L=leaf['base_load_W'][m//15];f=-L+p+discharge-demand[b][m];gvar=-Q(33,100)*L
                assert abs(f)<=1000*c['grid_cap_kW'] and abs(gvar)<=1000*c['grid_cap_kW']
                baseline_flow=-L-demand[b][m]
                baseline_voltage=1+(rr*baseline_flow+xx*gvar)/(10**6*base**2)
                assert demand[b][m]<=1000*c['grid_cap_kW'] and abs(baseline_flow)<=1000*c['grid_cap_kW'] and Q(9,10)<=baseline_voltage<=Q(105,100)
                # Endpoint code uses kW flow. Here flows are W, so the denominator is 10^6*kV^2.
                volt=1+(rr*f+xx*gvar)/(10**6*base**2);assert Q(9,10)<=volt<=Q(105,100)
                volt_min=min(volt_min,volt);volt_max=max(volt_max,volt);pmax=max(pmax,g)
                raw_grid+=c['tariff_microEUR_kWh'][m//60]*g;raw_nores+=c['tariff_microEUR_kWh'][m//60]*demand[b][m]
                charge_in+=charge;charge_out+=discharge;direct+=p
            assert e>=500*bat
            report.append(dict(leaf=b,scenario=w,PV_direct_kWh=str(Q(direct,60000)),BES_charge_kWh=str(Q(charge_in,60000)),BES_discharge_kWh=str(Q(charge_out,60000)),end_BES_Wh=str(e),min_voltage=str(volt_min),max_grid_kW=str(Q(pmax,1000))))
            volts.append(volt_min)
    grid=Q(raw_grid,180000000000);v=asset+grid;nores=nochargercost+Q(raw_nores,180000000000)
    return v

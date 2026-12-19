"""Independent rational lower and upper checks for both complete economic dispatches."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter


def economic_and_grid(case, cert, name):
    e=case["electric_bus"];a=case["apdn"];p=cert[name]
    chains=cert["energy_chains"];n=len(a["nodes"]);T=len(e["time_minutes"])
    cb={int(k):Q(v) for k,v in e["terminals_kw"].items()}
    cb[e["return_depot"]]=Q(e["depot_kw"]);times=e["time_minutes"]
    charges=defaultdict(Q);loads=defaultdict(Q);site_load=defaultdict(Q)
    price=list(map(Q,a["market_base_price"]))
    for b,j,s,t,pow_text in p["charging_power"]:
        power=Q(pow_text);assert 0<power<=cb[s] and t in times and j in chains[b]
        assert not charges[b,j,s,t]
        charges[b,j,s,t]=power;site_load[s,t]+=power;loads[t]+=power
    shared=all(x<=cb[s] for (s,t),x in site_load.items())
    if name=="shared_charging":assert shared
    # A first-stage solution needs one bus for each interval in its largest clique.
    ready=[u+v+w for u,v,w in zip(case["end"],case["service_duration"],case["deadhead_duration"])]
    max_overlap=max(sum(start<=t<f for start,f in zip(case["start"],ready)) for t in case["start"])
    assert max_overlap==len(chains) and sorted(j for chain in chains for j in chain)==case["service_trips"]
    for c in chains:
        assert all(ready[i]<=case["start"][j] for i,j in zip(c,c[1:]))
    pot=p["dual_potential_by_stage"];spot=p["dual_potential_by_site"];sink=p["dual_sink"]
    # Individual arc potentials give a check of the continuous min-cost LP dual,
    # independently of NetworkX and of the producing solver's integrality.
    q0=p["energy_units_per_kwh"];c0=p["cost_units_per_price"]
    dual=Q(0);rate=Q(e["rate_kwh_km"])
    used=set()
    for b,c in enumerate(chains):
        soc=Q(e["battery_kwh"])*Q(e["upper_soc"]);max_soc=soc;floor=Q(e["battery_kwh"])*Q(e["lower_soc"])
        for k,j in enumerate(c):
            incoming=Q(e["outbound_minutes"][j],2) if not k else Q(e["deadhead_after_trip_km"][c[k-1]])
            loss=rate*(Q(e["service_km"][j])+incoming)
            if k+1<len(c):
                l=case["end"][j]+case["deadhead_duration"][j]
                u=case["start"][c[k+1]]-case["deadhead_duration"][c[k+1]]
                s=e["terminal_apdn_node"][j]
            else:
                loss+=rate*Q(e["inbound_minutes"][j],2)
                l=case["end"][j]+e["inbound_minutes"][j];u=times[-1];s=e["return_depot"]
            v=pot[b][k]
            dual+=(sink-v)*loss*q0
            soc-=loss;assert floor<=soc<=max_soc
            for h,t in enumerate(times):
                if not l<=t<=u:continue
                power=charges.get((b,j,s,t),Q(0))
                if power:used.add((b,j,s,t))
                soc+=power/T
                dual+=cb[s]*q0/T*min(0,price[h]*c0+v-spot[str(s)][h])
            assert floor<=soc<=max_soc
            if k+1<len(c):dual+=Q(210*q0)*min(0,v-pot[b][k+1])
        assert soc==max_soc
    assert used==set(charges)
    for s in cb:
        for h,t in enumerate(times):
            v=spot[str(s)][h]
            if v is not None:
                maxpower=cb[s]*(1 if name=="shared_charging" else len(chains))
                dual+=maxpower*q0/T*min(0,v-sink)
    primal=sum(price[h]*loads[t] for h,t in enumerate(times))
    assert primal==Q(p["cost"])==dual*T/(q0*c0)

    factors=list(map(Q,a["demand_factors"]));pv=list(map(Q,a["availability_by_minute"]))
    peak_p=list(map(Q,a["active_peak_kw"]));peak_q=list(map(Q,a["reactive_peak_kvar"]))
    sbase=Q(a["base_kva"]);r=list(map(Q,a["r_pu"]));x=list(map(Q,a["x_pu"]))
    assert a["branches"]==[[i,i+1] for i in range(1,n)] and len(r)==len(x)==n-1
    vmax=Q(a["source_voltage_magnitude_pu"])**2;vmin=Q(a["voltage_min_magnitude_pu"])**2
    asserting=[];economic=Q(0);sw=Q(0);capfrac=Q(a["individual_hour_cap_fraction"]);budget=Q(a["shifted_or_curtailed_total_fraction"])*sum(factors)
    cw=Q(a["customer_compensation_per_kwh"]);unserved=Q(a["unserved_compensation_per_kwh"])
    for w in a["scenarios"]:
        pm,sm,prob=map(Q,(w["price_multiplier"],w["pv_multiplier"],w["probability"]))
        offer=cert["dr_by_market_multiplier"][str(pm)]
        lc=list(map(Q,offer["cut_per_kw_peak"]));ls=list(map(Q,offer["shift_per_kw_peak"]))
        gamma=Q(offer["dual_capacity"]);z=Q(offer["dual_energy"])
        assert gamma>=0 and T*unserved>=z and len(lc)==len(ls)==T
        cost=Q(0);bound=-gamma*budget;grid_cost=Q(0)
        for h,t in enumerate(times):
            m=pm*price[h];u=factors[h]*capfrac
            assert 0<=lc[h]<=u and 0<=ls[h]<=u
            cost+=(cw-m)*lc[h]+m*ls[h]
            bound+=u*(min(0,cw-m+z+gamma)+min(0,m-z))
            grid_cost+=m*(factors[h]*sum(peak_p)-len(a["pv_nodes"])*a["pv_capacity_kw"]*min(1,pv[h]*sm))
        assert cost==bound==Q(offer["adjustment_per_kw_peak"]) and Q(offer["clearing_price"])==cw
        assert sum(lc)==sum(ls)<=budget
        economic+=prob*(grid_cost+sum(peak_p)*cost+pm*primal);sw+=prob
    assert sw==1
    # Interval certificate for the full constructive solution of (25)-(32).
    # Conservative suffix load bounds apply simultaneously at all 720*16 times.
    # Both upper and lower voltage limits and every cone must follow.
    abs_bus=max(loads.values(),default=Q(0))
    for I in [60,80,100,120,160,200,320,600]:
        low_drop=Q(0);high_drop=Q(0);minimum_low=None;max_p=Q(0);max_q=Q(0)
        for b in range(n-1):
            plow=(min(factors)*(1-capfrac)*sum(peak_p[b:])-a["pv_capacity_kw"]*sum(s>=b+1 for s in a["pv_nodes"]))/sbase
            phigh=(max(factors)*(1+capfrac)*sum(peak_p[b:])+abs_bus)/sbase+sum(r[b:])*I
            qlow=min(factors)*sum(peak_q[b:])/sbase
            qhigh=max(factors)*sum(peak_q[b:])/sbase+sum(x[b:])*I
            low_drop+=2*(r[b]*plow+x[b]*qlow)+(r[b]**2+x[b]**2)*I
            high_drop+=2*(r[b]*phigh+x[b]*qhigh)+(r[b]**2+x[b]**2)*I
            minimum_low=low_drop if minimum_low is None else min(minimum_low,low_drop)
            max_p=max(max_p,abs(plow),abs(phigh));max_q=max(max_q,qhigh)
        vfloor=vmax-high_drop;cone=vfloor*I-max_p**2-max_q**2
        if minimum_low>=0 and vfloor>=vmin and cone>=0:break
    else:raise AssertionError("Interval did not certify the complete radial witness")
    return dict(fleet_size=max_overlap,procurement_cost=max_overlap*case["procurement_unit_cost"],
        global_value_original_positive_payment=str(economic),zero_physical_voltage_penalty=True,
        shared_station_limits=shared,absolute_time_peak_kw=str(abs_bus),uniform_squared_current=I,
        min_squared_voltage_bound=str(vfloor),max_squared_voltage_bound=str(vmax),min_cone_slack=str(cone),
        model_evaluations=n*T*len(a["scenarios"]))

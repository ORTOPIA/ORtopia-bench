"""Replay the cyclic schedules, min-cost dual, and power-flow certificates independently."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter


def check(d,record,mode,part,base):
    e=d["electric_bus"];a=d["apdn"];times=e["time_minutes"]
    nt=len(times);risk=d["apdn"]["scenarios"]
    rate=Q(e["rate_kwh_km"]);cap={int(k):Q(v) for k,v in e["terminals_kw"].items()};cap[7]=Q(e["depot_kw"])
    bytrip=defaultdict(dict);byclock=defaultdict(Q);bystation=defaultdict(Q)
    prices=dict(zip(times,map(Q,a["market_base_price"])))
    for v,j,s,t,vv in part["power"]:
        assert (s,t) not in bytrip[v,j] and t in prices and s in cap
        p=Q(vv);assert p>0
        bytrip[v,j][s,t]=p;byclock[t]+=p;bystation[s,t]+=p
    direct=sum(prices[t]*p for t,p in byclock.items());assert direct==Q(part["energy_cost"])
    if mode=="shared":assert all(p<=cap[s] for (s,t),p in bystation.items())
    lower=Q(0);out_of_window=Q(0);early=Q(0);visited=set()
    K=3600
    physical=mode!="unmasked_individual"
    if physical:assert part["energy_quantum_denominator"]==K and part["tariff_scale"]==100
    for v,chain in enumerate(record["actual_chains"]):
        depart=d["start"][chain[0]]-e["outbound_minutes"][chain[0]]
        ret=d["end"][chain[-1]]+e["inbound_minutes"][chain[-1]]
        if physical:assert part["window_by_chain"][v]["absolute_window"]==[ret,1440+depart]
        soc=Q(e["upper_soc"])*e["battery_kwh"];top=soc;floor=Q(e["lower_soc"])*e["battery_kwh"]
        for k,j in enumerate(chain):
            visited.add((v,j))
            used=bytrip[v,j]
            miles=(Q(e["outbound_minutes"][j],2) if not k else Q(e["deadhead_after_trip_km"][chain[k-1]]))+Q(e["service_km"][j])
            if k+1<len(chain):
                s=e["terminal_apdn_node"][j]
                allowed={t for t in times if d["end"][j]+d["deadhead_duration"][j]<=t<=d["start"][chain[k+1]]-d["deadhead_duration"][chain[k+1]]}
            else:
                s=e["return_depot"];miles+=Q(e["inbound_minutes"][j],2)
                # Physical clock t lies on the after-return arc iff its forward
                # distance from return modulo one day does not exceed its length.
                allowed={t for t in times if (t-ret)%1440<=1440+depart-ret}
            take=rate*miles;soc-=take;assert floor<=soc<=top
            for (site,t),p in used.items():
                assert s==site
                if physical or t in allowed:
                    assert p<=cap[s] and t in allowed
                else:out_of_window+=p/nt
                if k==len(chain)-1 and t<=depart:early+=p/nt
            soc+=sum(used.values(),Q(0))/nt;assert floor<=soc<=top
            if not physical:
                lower+=take*nt*min(prices.values())
                continue
            h=part["stage_potential"][v][k];lower+=(part["sink_potential"]-h)*take*K
            for t in allowed:
                price=prices[t]*100;hs=part["time_potential"][str(s)][t//2]
                lower+=cap[s]*K/nt*min(0,h-hs+price)
            if k+1<len(chain):lower+=Q(210*K)*min(0,h-part["stage_potential"][v][k+1])
        assert soc==top
    assert visited==set(bytrip)
    if physical:
        for s in cap:
            m=1 if mode=="shared" else len(record["actual_chains"])
            for hs in part["time_potential"][str(s)]:
                if hs is not None:lower+=cap[s]*m*K/nt*min(0,hs-part["sink_potential"])
        lower*=Q(nt,K*100)
    else:
        assert out_of_window==Q(part["off_window_kwh"])
    assert lower==direct
    fin=Q(base["expected_external_load_pv_and_dr_cost"])+direct
    assert fin==Q(part["market_and_follower_payment"])
    net=a["nodes"];dp=list(map(Q,a["active_peak_kw"]));dq=list(map(Q,a["reactive_peak_kvar"]))
    rs=list(map(Q,a["r_pu"]));xs=list(map(Q,a["x_pu"]))
    f=list(map(Q,a["demand_factors"]));gamma=Q(a["individual_hour_cap_fraction"]);unit=a["base_kva"]
    vmax=Q(a["voltage_max_magnitude_pu"])**2;vmin=Q(a["voltage_min_magnitude_pu"])**2
    for I in (60,80,100,140,200,400,600):
        pi=qi=Q(0);lowerdrop=upperdrop=Q(0);valid=True
        for k,(r,x) in enumerate(zip(rs,xs)):
            lp=(sum(dp[k:])*min(f)*(1-gamma)-a["pv_capacity_kw"]*sum(j>=k+1 for j in a["pv_nodes"]))/unit
            hp=(sum(dp[k:])*max(f)*(1+gamma)+max(byclock.values()))/unit+I*sum(rs[k:])
            lq=sum(dq[k:])*min(f)/unit;hq=sum(dq[k:])*max(f)/unit+I*sum(xs[k:])
            lowerdrop+=2*(r*lp+x*lq)+(r*r+x*x)*I
            upperdrop+=2*(r*hp+x*hq)+(r*r+x*x)*I
            valid=valid and lowerdrop>=0
            pi=max(pi,abs(lp),abs(hp));qi=max(qi,hq)
        gap=(vmax-upperdrop)*I-pi**2-qi**2
        if valid and vmax-upperdrop>=vmin and gap>=0:break
    else:raise ValueError("Radial witness needs a sharper interval")
    return dict(global_economic_lower=str(fin),attained_economic_value=str(fin),gap="0",
                after_midnight_before_departure_kwh=str(early),outside_physical_depot_window_kwh=str(out_of_window),
                node_time_scenario_count=len(net)*len(times)*len(risk),squared_current=I,
                squared_voltage_lower=str(vmax-upperdrop),squared_voltage_upper=str(vmax),cone_slack_lower=str(gap),
                signed_slack_global_lower=str(fin+len(net)*nt*a["voltage_penalty"]*(vmin-vmax)),
                signed_slack_feasible_upper=str(fin+len(net)*nt*a["voltage_penalty"]*(vmin-vmax+upperdrop)))

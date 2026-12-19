"""Price-based original bilevel (41) and original follower (33)-(40).

Solve shared/individual power scheduling as a min-cost network and construct
the original radial cone and a follower-optimal response to a constant offer.
All published objective arithmetic and optimality witnesses are rational.
"""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter

import networkx as nx
import numpy as np

from charge_capacity import problem

HOME_DIR = Path(__file__).resolve().parent


def pricing_flow(d, shared):
    buses, caps = problem(d)
    clocks=d["electric_bus"]["time_minutes"]
    nt=len(clocks)
    prices=list(map(F,d["apdn"]["market_base_price"]))
    price_at=dict(zip(clocks,prices))
    scale=3600
    cost_scale=100
    g=nx.DiGraph()
    total=0
    for vehicle, route in enumerate(buses):
        for i,(trip,site,spent,times) in enumerate(route):
            supply=spent*scale
            assert supply.denominator==1
            total+=int(supply)
            node=("b",vehicle,i)
            g.add_node(node,demand=-int(supply))
            if i+1<len(route):
                g.add_edge(node,("b",vehicle,i+1),capacity=210*scale,weight=0)
            on_site=int(caps[site]*scale/nt)
            assert on_site==caps[site]*scale/nt
            for t in times:
                slot=("s",site,t)
                cost=price_at[t]*cost_scale
                assert cost.denominator==1
                g.add_edge(node,slot,capacity=on_site,weight=int(cost))
                g.add_edge(slot,"end",capacity=on_site if shared else len(buses)*on_site,weight=0)
    g.add_node("end",demand=total)
    value,x=nx.network_simplex(g)

    # Nonnegative reduced costs on every residual arc certify optimality even
    # if all power variables may vary over the reals.
    nodes=list(g);ids={n:i for i,n in enumerate(nodes)}
    arcs=[];balances=defaultdict(int);primal=0
    for a,b,attr in g.edges(data=True):
        f=x[a][b];w=attr["weight"];cap=attr["capacity"]
        assert 0<=f<=cap
        balances[b]+=f;balances[a]-=f;primal+=f*w
        if f<cap:arcs.append((ids[a],ids[b],w))
        if f:arcs.append((ids[b],ids[a],-w))
    assert value==primal and all(balances[n]==g.nodes[n].get("demand",0) for n in g)
    src,dst,wt=np.array(arcs,dtype=np.int64).T
    potentials=np.zeros(len(nodes),np.int64)
    for _ in range(len(nodes)):
        old=potentials.copy()
        np.minimum.at(potentials,dst,old[src]+wt)
        if np.array_equal(old,potentials):break
    assert np.all(potentials[dst]<=potentials[src]+wt)
    prices_by_stage=[[int(potentials[ids["b",v,k]]) for k in range(len(r))] for v,r in enumerate(buses)]
    prices_by_site={str(s):[int(potentials[ids[("s",s,t)]]) if ("s",s,t) in ids else None for t in clocks] for s in caps}
    sparse=[];aggregate=defaultdict(F)
    for v,r in enumerate(buses):
        debt=F(0)
        for k,(trip,site,spent,times) in enumerate(r):
            debt+=spent
            assert debt<=210
            for t in times:
                power=F(x["b",v,k]["s",site,t]*nt,scale)
                if power:
                    sparse.append([v,trip,site,t,str(power)])
                    aggregate[site,t]+=power;debt-=power/nt
            assert 0<=debt<=210
        assert debt==0
    cost=F(value*nt,scale*cost_scale)
    assert sum(price_at[t]*p for (_,t),p in aggregate.items())==cost
    obeys=all(p<=caps[s] for (s,_),p in aggregate.items())
    assert obeys or not shared
    return dict(cost=str(cost),shared_capacity_respected=obeys,charging_power=sparse,
        energy_units_per_kwh=scale,cost_units_per_price=cost_scale,
        dual_potential_by_stage=prices_by_stage,dual_potential_by_site=prices_by_site,dual_sink=int(potentials[ids["end"]]))


def response(d, multiplier):
    net=d["apdn"]
    factors=list(map(F,net["demand_factors"]))
    prices=[multiplier*F(x) for x in net["market_base_price"]]
    c=F(net["customer_compensation_per_kwh"])
    ns=F(net["unserved_compensation_per_kwh"])
    upper=[F(net["individual_hour_cap_fraction"])*v for v in factors]
    daycap=sum(factors)*F(net["shifted_or_curtailed_total_fraction"])
    order=sorted(range(len(factors)),key=lambda t:prices[t])
    low=0;high=len(order)-1;amount=F(0)
    shift=[F(0)]*len(order);cut=shift.copy()
    while low<high and prices[order[high]]-prices[order[low]]>c and amount<daycap:
        i,j=order[low],order[high]
        add=min(upper[i]-shift[i],upper[j]-cut[j],daycap-amount)
        assert add>0
        shift[i]+=add;cut[j]+=add;amount+=add
        low+=shift[i]==upper[i];high-=cut[j]==upper[j]
    assert sum(cut)==sum(shift)==amount<=daycap and all(0<=a<=u and 0<=b<=u for a,b,u in zip(cut,shift,upper))
    assert len(order)*ns>max(prices)
    adjustment=sum(p*(s-k)+c*k for p,s,k in zip(prices,shift,cut))
    # Dual for net-energy-zero shifts at two capped volumes. Let z be the
    # marginal low purchase cost, theta (nonnegative) the daily-cap rent.
    buckets=defaultdict(F)
    for price,cap in zip(prices,upper):buckets[price]+=cap
    # At a completely consumed marginal time band choose any z in the dual
    # interval. Enumerating all marginal price levels keeps this check simple.
    dual=None
    for z in sorted(set(prices)|{p-c for p in prices}):
        thetas={F(0)}|{max(F(0),p-c-z) for p in prices}
        for theta in sorted(thetas):
            # minimize (p-z) shift + (c-p+z+theta) cut - theta*daycap
            candidate=sum(u*(min(F(0),p-z)+min(F(0),c-p+z+theta)) for p,u in buckets.items())-theta*daycap
            if candidate==adjustment:
                dual=(z,theta);break
        if dual:break
    assert dual is not None
    return adjustment,dict(shift_per_kw_peak=list(map(str,shift)),cut_per_kw_peak=list(map(str,cut)),
        clearing_price=str(c),equilibrium_value="0",dual_energy=str(dual[0]),dual_capacity=str(dual[1]))


def voltage_bounds(d):
    a=d["apdn"];e=d["electric_bus"]
    n=len(a["nodes"]);L=n-1
    rr=list(map(F,a["r_pu"]));xx=list(map(F,a["x_pu"]))
    dp=list(map(F,a["active_peak_kw"]));dq=list(map(F,a["reactive_peak_kvar"]))
    factors=list(map(F,a["demand_factors"]));peak=F(a["pv_capacity_kw"])
    base=F(a["base_kva"]);max_load=sum(e["terminals_kw"].values())+e["depot_kw"]
    phi=F(a["individual_hour_cap_fraction"]);I=F(60)
    vmax=F(a["voltage_max_magnitude_pu"])**2;vmin=F(a["voltage_min_magnitude_pu"])**2
    assert F(a["source_voltage_magnitude_pu"])**2==vmax and min(dp+dq)>=0 and not any(a["capacitor_kvar"])
    prefix=F(0);ub_loss=[];min_prefix=[]
    pbound=F(0);qbound=F(0)
    for k in range(L):
        plo=(sum(dp[k:])*min(factors)*(1-phi)-peak*sum(j>=k+1 for j in a["pv_nodes"]))/base
        phi_k=(sum(dp[k:])*max(factors)*(1+phi)+max_load)/base+sum(rr[k:])*I
        qlo=sum(dq[k:])*min(factors)/base
        qhi=sum(dq[k:])*max(factors)/base+sum(xx[k:])*I
        prefix+=2*(rr[k]*plo+xx[k]*qlo)+(rr[k]**2+xx[k]**2)*I
        min_prefix.append(prefix)
        ub_loss.append(2*(rr[k]*phi_k+xx[k]*qhi)+(rr[k]**2+xx[k]**2)*I)
        pbound=max(pbound,abs(plo),abs(phi_k));qbound=max(qbound,qhi)
    floor=vmax-sum(ub_loss);margin=I*floor-pbound**2-qbound**2
    assert min(min_prefix)>0 and floor>vmin and margin>0
    return (dict(squared_current_each_branch=str(I),minimum_squared_voltage=str(floor),physical_lower=str(vmin),
        physical_upper=str(vmax),minimum_positive_prefix_drop=str(min(min_prefix)),minimum_cone_slack=str(margin),
        construction="For every scenario and time set PV to available capped nameplate, pick specified DR and charging powers. Set terminal residual P_33=p_33,Q_33=q_33; recurse (25),(26) to the root and (29) forwards with I=60 in per-unit. Bounds cover every component."),
        vmin,vmax)


def coupled(d,ip,alternate):
    a=d["apdn"]
    sr=F(0);expect_market=F(0);n=len(a["nodes"])
    factors=list(map(F,a["demand_factors"]));nt=len(factors)
    price=list(map(F,a["market_base_price"]));pv=list(map(F,a["availability_by_minute"]))
    peak=sum(map(F,a["active_peak_kw"]));cap=a["pv_capacity_kw"]
    base_by_scenario=[];dispatches={}
    for w in a["scenarios"]:
        prob,mp,mv=map(F,(w["probability"],w["price_multiplier"],w["pv_multiplier"]))
        sr+=prob;expect_market+=prob*mp
        if mp not in dispatches:dispatches[mp]=response(d,mp)
        change,_=dispatches[mp]
        demand_cost=sum(p*mp*fac*peak for p,fac in zip(price,factors))
        solar_credit=sum(p*mp*len(a["pv_nodes"])*cap*min(F(1),s*mv) for s,p in zip(pv,price))
        base_by_scenario.append((prob,demand_cost-solar_credit+peak*change))
    assert sr==expect_market==1
    fixed=sum(q*c for q,c in base_by_scenario)
    voltage,lo,hi=voltage_bounds(d)
    shared=pricing_flow(d,True);individual=pricing_flow(d,False)
    upper=fixed+F(shared["cost"]);lower=fixed+F(individual["cost"])
    assert 0<lower<=upper
    return dict(instance=d["metadata"]["instance_id"],input_sha256=sha256(ip.read_bytes()).hexdigest(),
        original_follower_objective="(33) subject to (35)-(40); payment is the positive bilinear term in coupled objective (41), with first-stage optimum fixed. Lower response is selected jointly as in the paper's KKT method.",
        coupled_second_stage_market_plus_payment=dict(global_lower=str(lower),feasible_upper=str(upper),absolute_gap=str(upper-lower)),
        with_shared_station_nameplates=dict(global_lower=str(upper),achieved=str(upper),gap="0"),
        penalty_if_positive_part=dict(lower=str(lower),upper=str(upper),physical_violation="0"),
        if_signed_voltage_slack_is_allowed=dict(global_lower=str(lower-n*nt*a["voltage_penalty"]*(hi-lo)),
            feasible_upper=str(upper-n*nt*a["voltage_penalty"]*(F(voltage["minimum_squared_voltage"])-lo)),
            explanation="For each witness state choose delta=Vlower-V. The returned upper bound conservatively uses the lowest guaranteed V; the relaxed lower bound uses Vupper. Prices/payments follow (41)."),
        energy_chains=[x["chain"] for x in d["transit_witness"]["chains"]],changed_first_stage_tie=alternate,
        upper_voltage_and_cones=voltage,expected_external_load_pv_and_dr_cost=str(fixed),
        shared_charging=shared,individual_charging_relaxation=individual,
        dr_by_market_multiplier={str(k):dict(adjustment_per_kw_peak=str(v),**policy) for k,(v,policy) in dispatches.items()})

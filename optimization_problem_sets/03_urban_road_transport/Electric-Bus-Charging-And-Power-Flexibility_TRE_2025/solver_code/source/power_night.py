"""Periodic depot interval and an explicit nonphysical off-window relaxation."""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter

import networkx as nx
import numpy as np
from charge_capacity import problem


def depot_mask(depart,returned,clocks):
    # A trip starting at minute 0 can require departing on the preceding date.
    # Demand/prices recur daily. Take each actual charging interval once.
    finish=1440+depart
    assert returned<=finish<returned+1440
    return [t for t in clocks if returned<=t<=finish or returned<=t+1440<=finish]


def network(d,cap_mode):
    e=d["electric_bus"];a=d["apdn"];clocks=e["time_minutes"];T=len(clocks);K=3600
    rows,rate=problem(d)
    dags=[];g=nx.DiGraph();pool_size=len(rows)
    tariff={t:F(v) for t,v in zip(clocks,a["market_base_price"])}
    assert T==720 and clocks==list(range(0,1440,2))
    for b,row in enumerate(rows):
        j0=row[0][0];j1=row[-1][0]
        depart=d["start"][j0]-e["outbound_minutes"][j0]
        returned=d["end"][j1]+e["inbound_minutes"][j1]
        day0,depot,energy,_=row[-1]
        row[-1]=(day0,depot,energy,depot_mask(depart,returned,clocks))
        dags.append(dict(first_trip=j0,last_trip=j1,depart=depart,returned=returned,absolute_window=[returned,1440+depart]))
        for k,(trip,site,debt,ts) in enumerate(row):
            n=("bus",b,k);q=debt*K;assert q.denominator==1
            g.add_node(n,demand=-int(q))
            if k+1<len(row):g.add_edge(n,("bus",b,k+1),weight=0,capacity=210*K)
            for t in ts:
                s=("s",site,t);h=rate[site]*K/T;unit=tariff[t]*100
                assert h.denominator==1 and unit.denominator==1
                g.add_edge(n,s,weight=int(unit),capacity=int(h))
                g.add_edge(s,"sink",weight=0,capacity=int(h)*(1 if cap_mode=="shared" else pool_size))
    g.add_node("sink",demand=-sum(g.nodes[i].get("demand",0) for i in g))
    val,flow=nx.network_simplex(g)
    labels=list(g);index={v:i for i,v in enumerate(labels)}
    edges=[]
    for n,v,att in g.edges(data=True):
        f=flow[n][v]
        if f<att["capacity"]:edges.append((index[n],index[v],att["weight"]))
        if f:edges.append((index[v],index[n],-att["weight"]))
    u,v,weight=np.array(edges,dtype=np.int64).T
    h=np.zeros(len(labels),dtype=np.int64)
    for _ in labels:
        prev=h.copy()
        np.minimum.at(h,v,prev[u]+weight)
        if np.array_equal(prev,h):break
    assert np.all(h[v]<=h[u]+weight)
    schedule=[]
    for b,row in enumerate(rows):
        for i,(j,s,debt,ts) in enumerate(row):
            for t in ts:
                poww=F(flow[("bus",b,i)][("s",s,t)]*T,K)
                if poww:schedule.append([b,j,s,t,str(poww)])
    lower=sum(F(h[index[n]])*att.get("demand",0) for n,att in g.nodes(data=True))
    lower+=sum(att["capacity"]*min(0,att["weight"]+int(h[index[n]])-int(h[index[v]])) for n,v,att in g.edges(data=True))
    assert val==lower
    return dict(power=schedule,energy_cost=str(F(val*T,K*100)),window_by_chain=dags,
        stage_potential=[[int(h[index["bus",b,k]]) for k in range(len(row))] for b,row in enumerate(rows)],
        time_potential={s:[int(h[index[("s",s,t)]]) if ("s",s,t) in index else None for t in clocks] for s in rate},
        sink_potential=int(h[index["sink"]]),energy_quantum_denominator=K,tariff_scale=100)


def unmasked(d):
    e=d["electric_bus"];a=d["apdn"];clocks=e["time_minutes"];T=len(clocks)
    rows,rate=problem(d);tariff=dict(zip(clocks,map(F,a["market_base_price"])))
    lowest=min(tariff.values());cheapest=[t for t in clocks if tariff[t]==lowest]
    power=[];expense=F(0);offwindow=F(0)
    for b,row in enumerate(rows):
        req=sum(item[2] for item in row)
        first=row[0][0];last,site,_,_=row[-1]
        depart=d["start"][first]-e["outbound_minutes"][first]
        ret=d["end"][last]+e["inbound_minutes"][last]
        allowed=set(depot_mask(depart,ret,clocks))
        flat=req*T/len(cheapest);inside=min(flat,rate[site])
        outside=[t for t in cheapest if t not in allowed]
        extra=req*T-inside*len(cheapest)
        assert extra==0 or outside
        for t in cheapest:
            val=inside if t in allowed else inside+extra/len(outside)
            assert val>=0 and (t not in allowed or val<=rate[site])
            if val:
                power.append([b,last,site,t,str(val)])
                if t not in allowed:offwindow+=val/T
        expense+=req*T*lowest
    return dict(power=power,energy_cost=str(expense),off_window_kwh=str(offwindow),
        scope="Nonnegative charging but the printed in-window implication is the only power bound. No station sharing or off-window zero is imposed. Each bus charges just enough energy at the minimum price. Off-window power is physically inadmissible and is disclosed.")

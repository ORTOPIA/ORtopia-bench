"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'bts_alaska_banks_20261208') != 'bts_alaska_banks_20261208':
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
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


import csv,hashlib,os
from pathlib import Path
from fractions import Fraction as F
from bisect import bisect_right
from collections import Counter,defaultdict

def value(row):
    assert isinstance(row,list) and len(row)==2 and all(type(x) is int for x in row) and row[1]>0
    return F(*row)

def evaluate(a,s):
    cap={x["id"]:x["capacity"] for x in a["legs"]};paths=a["paths"];T=a["periods"]
    assert len(cap)==len(a["legs"])
    prices=s["leg_prices_cents"];quotas=s["allocated_expected_requests"]
    assert set(prices)==set(cap) and set(quotas)==set(paths) and all(type(v) is int and v>=0 for v in prices.values())
    byroute=defaultdict(Counter);cells=Counter();families=set()
    assert s["periods"]==T
    actual={k:(g["route"],g["legs"])for k,g in paths.items()}
    quarter=a["quarter_departures"]
    filename=Path(os.environ.get('ORTOPIA_EMPIRICAL_DIR','.' ))/'fares.csv'
    if not filename.is_file() or hashlib.sha256(filename.read_bytes()).hexdigest()!='068889cc445a34ad5a0d76cfd838d57305cffe36a1f1e4cf65912189355de472':
        raise FileNotFoundError("Supply the registered fare table with --empirical-dir")
    with filename.open(encoding="utf-8-sig")as fh:
        for row in csv.DictReader(fh):
            r=row["airport_path"];price=int(row["market_fare_cents"]);c=row["coupon_classes"]
            assert (r,price,c) not in families
            families.add((r,price,c));cells[r]+=1;byroute[r][price]+=int(row["survey_passengers"])
    assert cells==a["price_class_cells"]
    # Accumulated weight and revenue above any cutoff, without sharing solver code.
    prefix={}
    for route,ct in byroute.items():
        levels=sorted(ct);ws=[0];rs=[0]
        for f in levels:
            ws.append(ws[-1]+ct[f]);rs.append(rs[-1]+ct[f]*f)
        prefix[route]=(levels,ws,rs)
    lower=F(0);premium=F(0);expected=F(0);unconstrained=F(0);used=Counter();load=Counter()
    gross={};children=defaultdict(list);parent={};single={};numprod=0
    for g,(route,edges) in actual.items():
        legs=":".join(route.split(":")[:2]);weights=F(10,quarter[legs])*(value(a["request_weights"][g]) if "request_weights" in a else 1)
        pp,ww,rr=prefix[route];mass=ww[-1]*weights
        full=rr[-1]*weights;gross[g]=full
        q=value(quotas[g]);assert 0<=q<=mass
        # Quota fills the upper tail. Integrate receipts of the complementary lower tail.
        rejected=ww[-1]-q/weights
        n=bisect_right(ww,rejected)-1
        bottom=rr[n]+((rejected-ww[n])*pp[n] if n<len(pp) else 0)
        lower+=(rr[-1]-bottom)*weights
        toll=sum(prices[k] for k in edges)
        z=bisect_right(pp,toll)
        premium+=weights*(rr[-1]-rr[z]-toll*(ww[-1]-ww[z]))
        expected+=mass;unconstrained+=full
        for k in edges:used[k]+=q;load[k]+=mass
        numprod+=cells[route]
        if len(edges)==1:single[edges[0]]=g
        else:
            i,j=edges;assert i not in parent
            parent[i]=j;children[j].append((i,g))
    assert set(single)==set(cap) and not set(children).intersection(parent)
    assert math.ceil(2*expected)==T and expected/T==value(a["arrival_probability"]) and expected==value(a["expected_requests"])
    assert all(F(cap[k])-(T-1)*used[k]/T>=1 for k in cap)
    assert all(used[k]>=0 for k in cap)
    upper=sum(prices[k]*cap[k] for k in cap)+premium
    assert premium/T==value(s["theta_per_remaining_period_cents"])
    # At the last epoch, an available positive price leg minimizes the potential cost at x_i=1.
    # Enumerating center availability and optimizing each leaf independently gives the exact worst row.
    costscale={k:T*p for k,p in prices.items()}
    worst=F(0);rows=1;state_count=1;swappable=0;maxleaf=0
    for k in cap:state_count*=cap[k]+1
    for center in sorted(set(cap)-set(parent)):
        ls=children[center];maxleaf=max(maxleaf,len(ls))
        nogain=F(0);yesgain=gross[single[center]]-costscale[center]
        center_n=cells[actual[single[center]][0]]
        no_states=1;yes_states=cap[center]*(1<<center_n)
        for leaf,g in ls:
            leaf_g=gross[single[leaf]]-costscale[leaf]
            nogain+=max(F(0),leaf_g)
            yesgain+=max(F(0),leaf_g+gross[g])
            ln=cells[actual[single[leaf]][0]];cn=cells[actual[g][0]]
            no_states*=1+cap[leaf]*(1<<ln)
            yes_states*=1+cap[leaf]*(1<<(ln+cn))
        worst+=max(nogain,yesgain)
        rows*=no_states+yes_states
        if ls:swappable+=1
    assert worst<=premium and lower<=upper
    return upper

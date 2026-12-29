"""Independent primal checks for the registered empirical instance."""
import json
import math

import base64
import hashlib
import os
import sys
import zlib
from array import array
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path


class MissingObservations(Exception):
    pass


def tariffs(a, count):
    directory = os.environ.get("ORTOPIA_EMPIRICAL_DIR")
    if not directory:
        raise MissingObservations("Provide --empirical-dir containing tariffs.u32.zlib.b64")
    path = Path(directory) / "tariffs.u32.zlib.b64"
    try:
        packed = base64.b64decode(path.read_bytes().strip(), validate=True)
        decoder = zlib.decompressobj()
        raw = decoder.decompress(packed, 4*count+1)
    except (ValueError, zlib.error) as exc:
        raise MissingObservations("Invalid tariff table encoding") from exc
    if len(raw) != 4*count or not decoder.eof or decoder.unused_data or hashlib.sha256(raw).hexdigest() != a["tariff_sha256"]:
        raise MissingObservations("Tariff table differs from the registered empirical data")
    costs = array("I")
    costs.frombytes(raw)
    if sys.byteorder != "little":
        costs.byteswap()
    return costs


def evaluate(a, x):
    M, N, L = len(a["facility_ids"]), len(a["site_ids"]), len(a["leaves"])
    costs = tariffs(a, M*N)
    cap = a["module_capacity"]
    u = a["maintenance_per_slot_cents"]
    alpha,lam = Q(a["alpha"]),Q(a["risk_weight"])
    assert 0 < alpha < 1 and 0 <= lam <= 1
    assert type(u) is int and u>0 and len(cap)==M and all(type(k) is int and k>0 for k in cap)
    assert all(type(q["frequency"]) is int and q["frequency"]>0 for q in a["leaves"])
    assert len(x["leaves"]) == L, "Missing or extra scenario decisions"
    assert type(x["eta"]) is int, "Expected a CVaR threshold in cents"
    def stage(demand,xi,yi,prior):
        dx=dict(xi);assert len(dx)==len(xi) and all(type(i)==int and 0<=i<M and type(n)==int and n>0 for i,n in xi)
        available=Counter(prior)
        for i,n in xi:available[i]+=n*cap[i]
        sent=Counter();received=Counter();arcs=set();ship=0
        for i,j,n in yi:
            assert type(i)==type(j)==int and 0<=i<M and 0<=j<N and (i,j) not in arcs and type(n)==int and n>0
            arcs.add((i,j));sent[i]+=n;received[j]+=n;ship+=n*costs[j*M+i]
        assert len(dict(demand))==len(demand) and dict(received)==dict(demand)
        assert all(n<=available[i] for i,n in sent.items())
        return u*sum(available.values())+ship,available
    rc,root=stage(a['root_demand'],x['root_x'],x['root_y'],{})

    vals, freq = [], []
    for q,(dx,dy,excess) in zip(a["leaves"], x["leaves"], strict=True):
        price,_ = stage(q["demand"],dx,dy,root)
        assert type(excess) is int and excess == max(0,price-x["eta"]), "Inconsistent CVaR excess"
        vals.append(price)
        freq.append(q["frequency"])
    H=sum(freq);assert H==a['pooled_hours']
    def risk(y):
        # Direct finite-distribution tail integral, including fractional atom at VaR.
        remaining=(1-alpha)*H;tail=0
        for idx in sorted(range(L),key=lambda j:y[j],reverse=True):
            take=min(remaining,freq[idx]);tail+=take*y[idx];remaining-=take
            if not remaining:break
        assert not remaining
        return (1-lam)*Q(sum(k*c for k,c in zip(freq,y)),H)+lam*tail/((1-alpha)*H)
    eta=x['eta'];objective=rc+lam*eta+(1-lam)*Q(sum(f*v for f,v in zip(freq,vals)),H)+lam/(1-alpha)*Q(sum(f*q[2] for f,q in zip(freq,x['leaves'])),H)

    assert objective == rc+risk(vals), "Threshold disagrees with the direct tail integral"
    if "upper_cents" in x:
        assert objective == Q(x["upper_cents"]), "Inconsistent risk-adjusted cost"
    return objective



def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'olist_hourly_capacity_20261208') != 'olist_hourly_capacity_20261208':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (MissingObservations, OSError) as exc:
        return {"passed": None, "category": "missing_empirical_data", "reason": str(exc)[:300]}
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}

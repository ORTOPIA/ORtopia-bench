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
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


from collections import Counter,defaultdict

def evaluate(j,x):
    base=j["baseMVA"];assert base==100
    B={b["id"]:b for b in j["buses"]};G={g["bus"]:g for g in j["generators"]}
    A={(a["branch"],a["k"],a["l"]):a for a in j["arcs"]}
    X={r[0]:complex(*r[1:]) for r in x["buses"]}
    XG={r[0]:complex(*r[1:]) for r in x["generators"]}
    SF={tuple(r[:3]):complex(*r[3:]) for r in x["arcs"]}
    assert len(B)==len(j["buses"])==len(x["buses"]) and B.keys()==X.keys()
    assert len(G)==len(j["generators"])==len(x["generators"]) and G.keys()==XG.keys()
    assert len(A)==len(j["arcs"])==len(x["arcs"]) and A.keys()==SF.keys()
    assert all(math.isfinite(z.real) and math.isfinite(z.imag) for z in [*X.values(),*XG.values(),*SF.values()])
    family=defaultdict(float);classes=Counter()
    def ck(group,kind,res):family[group]=max(family[group],res,0.);classes[kind]+=1
    flow_sum=defaultdict(complex)
    for key,a in A.items():
        n,i,k=key;S=SF[key];vi=X[i];vj=X[k];w=vi.real**2+vi.imag**2
        dot=vi.real*vj.real+vi.imag*vj.imag;cross=vj.real*vi.imag-vi.real*vj.imag
        ck("branch_real","quadratic",abs(S.real-(-a["G"]*(w-dot)+a["B"]*cross)))
        ck("branch_reactive","quadratic",abs(S.imag-(a["B"]*(w-dot)+a["G"]*cross)))
        ck("series_thermal","quadratic",abs(S)**2-a["limit"]**2)
        ck("angle_lower","quadratic",a["alpha_min"]*dot-cross)
        ck("angle_upper","quadratic",cross-a["alpha_max"]*dot)
        ck("angle_domain","quadratic",-dot)
        flow_sum[i]+=S
    for i,b in B.items():
        w=abs(X[i])**2;pg=XG.get(i,0j)
        res=pg-complex(b["pd"],b["qd"])-complex(b["g"],-b["h"])*w-flow_sum[i]
        ck("real_balance","linear" if b["g"]==0 else "quadratic",abs(res.real))
        ck("reactive_balance","linear" if b["h"]==0 else "quadratic",abs(res.imag))
        ck("voltage_floor","quadratic",b["vmin"]**2-w)
        ck("voltage_ceiling","quadratic",w-b["vmax"]**2)
    for i,g in G.items():
        for name,val,lo,hi in [("p",XG[i].real,g["pmin"],g["pmax"]),("q",XG[i].imag,g["qmin"],g["qmax"])]:
            ck("gen_"+name,"scalar_bound",lo-val);ck("gen_"+name,"scalar_bound",val-hi)
    obj=math.fsum(g["C"][0]*XG[i].real**2+g["C"][1]*XG[i].real+g["C"][2] for i,g in G.items())
    assert max(family.values())<=1e-6, str(dict(family))
    meta={row["branch"]:row for row in j["pi_line_metadata"]}
    for key,a in A.items():
        branch,i,k=key
        line=meta[branch]
        y=1/complex(line["r"],line["x"])
        actual=y.conjugate()*(abs(X[i])**2-X[i]*X[k].conjugate())-1j*line["charging_total"]/2*abs(X[i])**2
        assert abs(actual)*base<=line["rate_A"]+1e-6*base
    return obj

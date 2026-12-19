"""Independent primal checks for the registered empirical instance."""
import base64
import collections
import gzip
import io
import json
import math
import zlib


def scenario_rows(encoded, count):
    if isinstance(encoded, list):
        assert len(encoded) == count, "Wrong number of scenarios"
        yield from encoded
        return
    assert encoded["encoding"] == "gzip+base64" and encoded["format"] == "jsonl", "Unsupported scenario encoding"
    data = base64.b64decode(encoded["data"], validate=True)
    with gzip.GzipFile(fileobj=io.BytesIO(data)) as src:
        for i in range(count):
            line = src.readline(8 * 1024 * 1024 + 1)
            assert line and len(line) <= 8 * 1024 * 1024, "Missing or oversized scenario"
            yield json.loads(line)
        assert not src.read(1), "Unexpected extra scenarios"


def evaluate(model, solution):
    for field in ("hardening_power", "hardening_comm"):
        validate_index_list(solution[field])
    install = solution["install_candidate_der"]
    assert type(install) is int and install in (0, 1), "Nonbinary DER investment"
    records = scenario_rows(solution["scenarios"], len(model["single_contingencies"]) + 1)
    value, _ = verify_grid(model, solution, records)
    return value


def validate_index_list(values):
    assert isinstance(values, list) and all(type(i) is int for i in values), "Invalid index list"
    assert len(values) == len(set(values)), "Duplicate index"


def validate_numbers(values):
    assert isinstance(values, list)
    assert all(type(x) in (int, float) and math.isfinite(x) for x in values), "Invalid physical quantity"


def verify_grid(d,sol,records):
    E=d["edges"];Buses=d["node_count"];L=len(E);C=d["comm_edges"];F=len(C);I=L+F
    ns=d["switch_controls"];sw=set(map(int,ns));crit=set(d["critical_nodes"]);eligible=set(d["single_contingencies"])
    control={0,d["candidate_der_node"]}|set(ns.values())
    gen_node=[0,d["candidate_der_node"]]
    hp=set(sol["hardening_power"]);hc=set(sol["hardening_comm"])
    eligible_c={j for j,c in enumerate(C) if c[2] in eligible}
    avail=eligible|{L+j for j in eligible_c};invest=hp|{L+j for j in hc}
    assert hp<=eligible and hc<=eligible_c
    assert E and len(E)==Buses-1 and len(C)==d["dummy"] and len({(e["from"],e["to"]) for e in E})==L
    assert all(e["to"]==n+1 and 0<=e["from"]<e["to"] for n,e in enumerate(E))
    assert len({(x,y) for x,y,*_ in C})==F
    P,Q=d["nominal_p_kw"],d["nominal_q_kvar"];M=sum(P);mc=len(control);K=d["polygon_sides"]
    angles=[(math.sin(n*2*math.pi/K)-math.sin((n-1)*2*math.pi/K),math.cos(n*2*math.pi/K)-math.cos((n-1)*2*math.pi/K)) for n in range(1,K+1)]
    rk=math.sin(2*math.pi/K);lo,hi=[x*x for x in d["operating_voltage_bounds_pu"]]
    categories=collections.Counter();maxerr=0.;scenarios=set();fingerprints=set()
    min_served={"total_p":1.0,"total_q":1.0,"critical_p":1.0,"critical_q":1.0};voltage_range=[float("inf"),0.]
    quant=[P,Q,[p if i in crit else 0 for i,p in enumerate(P)],[q if i in crit else 0 for i,q in enumerate(Q)]]
    flow_upper=d["boundary_generator_limits_kw_kvar"];candidate_cap=d["candidate_der_kva"]
    # Each row is a <=0 residual. Equalities send abs(lhs-rhs). Domain checks are independent.
    def rows(label,*errors):
        nonlocal maxerr
        categories[label]+=len(errors)
        if not all(map(math.isfinite, errors)): raise ValueError("Nonfinite residual")
        r=max(errors,default=0)
        if not math.isfinite(r) or r>1e-6:raise ValueError((label,scenario,r))
        maxerr=max(maxerr,r)
    for z in records:
        assert type(z["scenario"]) is int, "Invalid scenario ID"
        for field in ("h_ones", "t_ones", "b_ones", "b0_ones", "y_ones", "gamma_one_nodes"):
            validate_index_list(z[field])
        for field in ("x", "z", "u", "g_p", "g_q", "v_squared", "delivered_p", "delivered_q", "communication_flow"):
            validate_numbers(z[field])
        for field in ("p_endpoint", "q_endpoint"):
            assert isinstance(z[field], list)
            for pair in z[field]:
                validate_numbers(pair)
                assert len(pair) == 2, "Expected both flow endpoints"
        scenario=z["scenario"];assert scenario not in scenarios;scenarios.add(scenario)
        damaged=set() if scenario==-1 else {scenario}|{L+j for j,c in enumerate(C) if c[2]==scenario}
        signature=tuple(sorted(damaged));assert signature not in fingerprints;fingerprints.add(signature)
        x=z["x"];active=z["z"];hard=set(z["h_ones"]);t=set(z["t_ones"]);b=set(z["b_ones"]);b0=set(z["b0_ones"]);u=z["u"]
        gp,gq=z["g_p"],z["g_q"];v=z["v_squared"];dp,dq=z["delivered_p"],z["delivered_q"]
        pp,qq=z["p_endpoint"],z["q_endpoint"];fc=z["communication_flow"];gamma=set(z["gamma_one_nodes"])
        assert len(x)==I and len(active)==len(pp)==len(qq)==L and len(fc)==F and len(gp)==len(gq)==len(u)==2
        assert len(dp)==len(dq)==len(v)==Buses and gamma<=control and not z["y_ones"]
        assert all(type(y)==int and y in [0,1] for y in x+active+u) and all(0<=idx<I for idx in hard|t) and all(0<=idx<L for idx in b|b0)
        for a in avail:rows("investment_link",int(a in hard)-int(a in invest))
        rows("investment_link",u[1]-sol["install_candidate_der"])
        for a in range(I):
            if a not in damaged:rows("existing_undamaged",abs(x[a]-1))
            if a not in sw:rows("no_switch",int(a in t))
            if a not in avail:rows("no_hardening",int(a in hard))
            rows("switch_availability",int(a in t)-x[a])
            if a in damaged:rows("damaged_availability",abs(x[a]-int(a in hard)))
        rows("existing_generator",abs(u[0]-1))
        rows("source_voltage",abs(v[d["root"]] - d["head_operating_voltage_pu"]**2))
        bp=[0.]*Buses;bq=[0.]*Buses
        for e,r in enumerate(E):
            i,j=r["from"],r["to"];a,a1=pp[e];q,q1=qq[e]
            T=r["limit_kva"];bh=int(e in b);br=int(e in b0)
            rows("active_line",abs(active[e]-x[e]+int(e in t)))
            rows("direction",-T*bh-a,a-T*(1-bh),-T*br-q,q-T*(1-br))
            rows("endpoint",abs(a+a1),abs(q+q1))
            bp[i]+=a;bp[j]+=a1;bq[i]+=q;bq[j]+=q1
            if r["kind"]=="transformer":
                for val,indicator in [(a,bh),(q,br)]:
                    lower,upper=d["transformer_phase_sharing"]
                    rows("quadratic_phase_sharing",(lower+(upper-lower)*indicator)*val-val,val-(upper+(lower-upper)*indicator)*val)
            drop=v[i]-v[j]-2*(r["r_pu_per_kw"]*a+r["x_pu_per_kvar"]*q)
            rows("conditional_voltage",drop-(hi-lo)*(1-active[e]),-drop-(hi-lo)*(1-active[e]))
            for a,q in [(a,q),(a1,q1)]:
                rows("polygon",*(cx*a-sy*q-rk*T for cx,sy in angles))
                rows("flow_activity",a-M*active[e],-a-M*active[e],q-M*active[e],-q-M*active[e])
        for k,node in enumerate(gen_node):
            bp[node]-=gp[k];bq[node]-=gq[k]
            for label,indicator in [("generation_availability",u[k]),("generation_control",int(node in gamma))]:
                gpmax,gqmax=flow_upper if k==0 else (candidate_cap,candidate_cap)
                rows(label,-gp[k],gp[k]-gpmax*indicator,gq[k]-gqmax*indicator, -gq[k]-gqmax*indicator)
        for i in range(Buses):
            rows("nodal_balance",abs(bp[i]+dp[i]),abs(bq[i]+dq[i]))
            rows("load_limits",-dp[i],dp[i]-P[i],-dq[i],dq[i]-Q[i])
            rows("voltage_limits",lo-v[i],v[i]-hi)
        for _phase in ["a","b","c"]:
            for target,demand,supplied,num in [(d["eta_total"],P,dp,range(Buses)),(d["eta_total"],Q,dq,range(Buses)),(d["eta_critical"],P,dp,crit),(d["eta_critical"],Q,dq,crit)]:
                rhs=target*sum(demand[i] for i in num)-sum(supplied[i] for i in num) if _phase=="b" else 0
                rows("phase_service",rhs)
        for name,supply,demand,idx in [("total_p",dp,P,range(Buses)),("total_q",dq,Q,range(Buses)),("critical_p",dp,P,crit),("critical_q",dq,Q,crit)]:
            min_served[name]=min(min_served[name],sum(supply[i] for i in idx)/sum(demand[i] for i in idx))
        voltage_range=[min(voltage_range[0],math.sqrt(min(v))),max(voltage_range[1],math.sqrt(max(v)))]
        excess=collections.Counter()
        for j,(p0,p1,_,_) in enumerate(C):
            excess[p1]+=fc[j];excess[p0]-=fc[j]
            rows("communication_capacity",fc[j]-mc*x[L+j],-fc[j]-mc*x[L+j])
        for i in range(d["dummy"]):
            rows("communication_balance",abs(excess[i]-int(i in gamma)))
            if i in control:rows("gamma_domain",-int(i in gamma),int(i in gamma)-1)
        for e in sw:rows("switch_control",int(e in t)-int(ns[str(e)] in gamma))
    assert scenarios==eligible|{-1}
    def cost(p,c):
        return (sum(E[j]["length_km"] for j in p)*d["hardening_usd_per_mile_power"]+
                sum(E[C[j][2]]["length_km"]*C[j][3] for j in c)*d["hardening_usd_per_mile_comm"])/1.609344
    installation = sol["install_candidate_der"] * (d["candidate_der_fixed_usd"] + candidate_cap * d["candidate_der_usd_per_kw"])
    return installation + cost(hp,hc),sum(categories.values())


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0165-EPRI-CKT5-ANONYMOUS-LATERAL-N1') != 'P0165-EPRI-CKT5-ANONYMOUS-LATERAL-N1':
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
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, EOFError, OSError, zlib.error, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}

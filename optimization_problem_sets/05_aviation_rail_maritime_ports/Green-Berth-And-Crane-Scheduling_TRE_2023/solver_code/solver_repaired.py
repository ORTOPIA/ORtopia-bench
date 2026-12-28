"""P204 original integer-slot feasible-plan solver; self-contained and Gurobi-free.
Old numerical-loop version is preserved; all KKT work is finite/deadline-aware.
The full mathematical model is not restricted to the heuristic candidate domain.
"""
import random, json, argparse
"""Pure exact lower response with bounded, deadline-aware numerical work."""
import math
import time


def check_deadline(deadline):
    if deadline is not None and time.monotonic() >= deadline:
        raise TimeoutError("3600-second monotonic solve budget exhausted")


def fuel_segments(ship):
    return ship.get("fuel_segments", [
        dict(name="HFO" if ship["scrubber"] else "LSMGO",
             distance=ship["distance"], price=ship["fuel_price"],
             main=ship["main"], aux=ship["aux"], design=ship["design"],
             v0=ship["v0"], vmin=ship["vmin"], vmax=ship["vmax"])])


def earliest_arrival(ship):
    segs = fuel_segments(ship)
    origin = ship["ETA"] - sum(g["distance"] / g["v0"] for g in segs)
    return origin + sum(g["distance"] / g["vmax"] for g in segs)


def convex_sailing_response(ship, si, deadline=None):
    check_deadline(deadline)
    active = [g for g in fuel_segments(ship) if g["distance"] > 0]
    if not active:
        raise ValueError("The selected sailing model requires positive total sailing distance")
    port = ship.get("port_fuel_price", ship["fuel_price"]) * ship.get("port_aux", ship["aux"])
    origin = ship["ETA"] - sum(g["distance"] / g["v0"] for g in active)
    data = []
    for g in active:
        w = g["distance"]
        lo, hi = w / g["vmax"], w / g["vmin"]
        K = g["price"] * g["main"] * w**3 / g["design"]**3
        D = g["price"] * g["aux"] - port
        if not all(math.isfinite(v) for v in (lo, hi, K, D)) or min(lo, hi, K) <= 0 or lo > hi:
            raise ValueError("invalid positive-distance fuel segment bounds")
        data.append((lo, hi, K, D))
    sumlo, sumhi = sum(x[0] for x in data), sum(x[1] for x in data)
    original_low, original_high = max(-origin, sumlo), min(si-origin, sumhi)
    tol = 1e-12 * max(1., abs(original_low), abs(original_high), sumhi)
    if original_low > original_high + tol:
        raise ValueError("no speed/arrival feasible interval beyond numerical roundoff tolerance")
    # Clamp cancellation-sized endpoint differences to the ACTUALLY reachable
    # box interval. This is not a relaxed business deadline. The later physical
    # validator still checks the original arrival inequality.
    low = min(sumhi, max(sumlo, original_low))
    high = min(sumhi, max(sumlo, original_high))
    if low > high:
        high = low
    def response(lam):
        return [min(hi, max(lo, (2*K/(D+lam))**(1/3))) if D+lam > 0 else hi
                for lo, hi, K, D in data]
    tau = response(0.)
    total = sum(tau)
    lam = 0.
    target = high if total > high + tol else low if total < low - tol else None
    iterations = 0
    if target is not None:
        target = min(sumhi, max(sumlo, target))
        # Analytic finite brackets from every box endpoint derivative.
        # No doubling while-loop and no possible multiplier infinity.
        left = min(2*K/hi**3-D for lo,hi,K,D in data)
        right = max(2*K/lo**3-D for lo,hi,K,D in data)
        margin = max(1., abs(left), abs(right)) * 1e-12
        left -= margin
        right += margin
        if not math.isfinite(left + right):
            raise ValueError("nonfinite KKT bracket")
        if target <= sumlo + tol:
            tau = [x[0] for x in data]
            lam = max(0., right)
        elif target >= sumhi - tol:
            tau = [x[1] for x in data]
            lam = min(0., left)
        else:
            if sum(response(left)) < target-tol or sum(response(right)) > target+tol:
                raise ArithmeticError("finite KKT bracket failed to contain reachable target")
            for iterations in range(1, 161):
                check_deadline(deadline)
                mid = (left + right) / 2
                candidate = response(mid)
                if abs(sum(candidate) - target) <= tol:
                    lam, tau = mid, candidate
                    break
                if sum(candidate) > target:
                    left = mid
                else:
                    right = mid
            else:
                lam = (left + right) / 2
                tau = response(lam)
            if abs(sum(tau)-target) > 10*tol:
                raise ArithmeticError("bounded KKT bisection did not converge")
    arrival = origin + sum(tau)
    rows, sailing = [], 0.
    for g, tt, (lo, hi, K, D) in zip(active, tau, data):
        v = g["distance"] / tt
        cost = g["price"] * (g["main"]*(v/g["design"])**3+g["aux"]) * tt
        sailing += cost
        rows.append(dict(**g, speed=v, time=tt, sailing_cost=cost, K=K, D=D,
                         stationarity=-2*K/tt**3+D+lam))
    return {"arrival": arrival, "sailing_cost": sailing, "port_fuel_cost_per_hour": port,
            "segments": rows, "speed": sum(g["distance"] for g in active)/sum(tau),
            "multiplier": lam, "total_time_bounds": [low, high],
            "raw_total_time_bounds": [original_low, original_high],
            "endpoint_roundoff_tolerance": tol, "bisection_iterations": iterations,
            "proof": "Strict convexity 6*K/tau^4>0, box stationarity and sum-time KKT; finite analytic brackets and monotonic deadline."}


def lower_exact(ship, si, di, berth, d, deadline=None):
    """Exact full-hour gamma response, retaining the original integer-slot form."""
    check_deadline(deadline)
    fuel = convex_sailing_response(ship, si, deadline)
    port, sailing, arrival = (fuel["port_fuel_cost_per_hour"],
                               fuel["sailing_cost"], fuel["arrival"])
    eligible = []
    if ship["SSE"] and berth["SSE"]:
        for t in range(d["H"]):
            if si <= t < di:
                eligible.append((d["tariff"][t] * ship["power"] - port, t))
    eligible.sort()
    best = None
    # The repaired fuel split has a nonnegative berthing-fuel duration.
    # Each gamma contributes ONE HOUR, not a fractional overlap.
    max_count = min(len(eligible), math.floor(di-si+1e-9))
    for k in range(max_count+1):
        check_deadline(deadline)
        selected = sorted(t for _, t in eligible[:k])
        fee = ship["port_fee"] * (d["rebate"] if k >= d["rebate_threshold"] else 1.)
        shore = sum(d["tariff"][t] * ship["power"] for t in selected)
        anchor = port * (si-arrival)
        berth_cost = port * (di-si-k)
        total = sailing + anchor + berth_cost + shore + fee
        if best is None or total < best["total_cost"] - 1e-9:
            best = dict(total_cost=total, sailing_cost=sailing, anchoring_cost=anchor,
                        berthing_fuel_cost=berth_cost, SSE_cost=shore, port_fee=fee,
                        SSE_periods=selected, SSE_hours=k,
                        gamma_it=[int(t in selected) for t in range(d["H"])],
                        lower_certificate={"fuel":fuel, "eligible_full_hours":len(eligible),
                                           "examined_cardinalities":max_count+1,
                                           "proof":"For each feasible integer gamma count, choose the cheapest increments; enumerate every count, including the fee threshold."})
    return fuel["speed"], arrival, best


def construct(d, order, variant, deadline=None):
    """Candidate generation only; no list-order restrictions enter the model."""
    plan = []
    H = d["H"]
    used = [0]*H
    used_q = [set() for _ in range(H)]
    occupied = [[False]*H for _ in d["berths"]]
    for i in order:
        check_deadline(deadline)
        ship = d["ships"][i]
        earliest = max(0, math.ceil(earliest_arrival(ship)-1e-10))
        work = round(ship["cargo"]/d["eta"])
        if abs(work*d["eta"]-ship["cargo"]) > 1e-8:
            raise ValueError("cargo is not an integer crane-hour multiple")
        choices = []
        for b, berth in enumerate(d["berths"]):
            if ship["length"] > berth["length"]:
                continue
            for cap in range(ship["qmin"], ship["qmax"]+1):
                # First feasible start for each cap/berth is enough for this
                # heuristic. It is not asserted to exhaust the upper domain.
                for si in range(earliest, H):
                    check_deadline(deadline)
                    remaining, rows = work, []
                    for t in range(si, H):
                        if occupied[b][t]:
                            break
                        options = [q for q in range(ship["qmin"], cap+1)
                                   if q <= remaining and used[t]+q <= d["cranes"]
                                   and q not in used_q[t]]
                        if options:
                            q = max(options)
                            rows.append({"t":t, "q":q, "value":1})
                            remaining -= q
                        if remaining == 0:
                            end = t+1
                            late = ship["penalty"]*(1+2*ship["SSE"]+ship["scrubber"])*max(0,end-ship["due"])
                            if variant == 0:
                                score = (late,end,si,b,cap)
                            elif variant == 1:
                                score = (late,si,end,b,cap)
                            else:
                                score = (late,end+0.1*cap,si,b)
                            choices.append((score,dict(ship=i,berth=b,start=si,departure=end,
                                                       y_itb=[{"t":si,"b":b,"value":1}],
                                                       x_itq=rows)))
                            break
                    if remaining == 0:
                        break
        if not choices:
            return None
        item = min(choices,key=lambda x:x[0])[1]
        plan.append(item)
        for row in item["x_itq"]:
            used[row["t"]] += row["q"]
            used_q[row["t"]].add(row["q"])
        for t in range(item["start"],item["departure"]):
            occupied[item["berth"]][t] = True
    return plan


def _sparse_port_rows(d,r):
    """Translate sparse crane pairs and verify declared shore hours.
    A single constant speed determines both sailing time and an admissible
    KKT multiplier. The original checker still tests all signs and costs.
    """
    rows=[];H=d['H']
    for item in r['vessel_responses']:
        if set(item)&{'x_itq','y_itb','gamma_it','lower_certificate','SSE_hours','SSE_periods'}:
            raise ValueError('Mixed sparse and expanded vessel decisions')
        i=item['ship'];sh=d['ships'][i]
        for name,expected in [('ship_id',i),('vessel',i),('vessel_id',i),('company',sh['company']),
                              ('berth_id',item['berth']),('berth_start',item['start']),
                              ('berth_end',item['departure']),('end',item['departure']),
                              ('actual_arrival',item['arrival']),('lower_cost',item['total_cost']),
                              ('cost',item['total_cost'])]:
            if item.get(name,expected)!=expected:raise ValueError('Inconsistent vessel alias '+name)
        pairs=item['x'];berth=item['y']
        if len(berth)==2 and all(type(j) is int for j in berth):berth=[berth]
        if len(berth)!=1:raise ValueError('Require a single berth marker')
        for name in ('order_time','marker','marker_time'):
            if item.get(name,berth[0][0])!=berth[0][0]:raise ValueError('Inconsistent berth marker')
        dense=[0]*H
        for t,q in pairs:
            if type(t) is not int or not 0<=t<H or dense[t]:raise ValueError('Invalid crane coordinates')
            dense[t]=q
        for name in ('crane_schedule','cranes','crane_assignments','crane_hours'):
            if name in item and item[name] not in (dense,pairs,[q for _,q in pairs]):
                raise ValueError('Inconsistent crane schedules')
        selected=item['shore_hours']
        if selected!=sorted(set(selected)) or any(type(t) is not int or not 0<=t<H for t in selected):
            raise ValueError('Invalid shore hours')
        gamma=[int(t in selected) for t in range(H)]
        if (item['gamma'] not in (gamma,selected) or item.get('sse_hours',selected)!=selected
                or item.get('shore_power_hours',selected)!=selected):
            raise ValueError('Inconsistent shore-power indicators')
        segments=fuel_segments(sh)
        if len(segments)!=1 or segments[0]['distance']<=0 or item['speed']<=0:
            raise ValueError('Require a single positive-distance fuel segment')
        g=segments[0];dist=g['distance'];time=dist/item['speed']
        origin=sh['ETA']-dist/g['v0']
        low=max(-origin,dist/g['vmax']);high=min(item['start']-origin,dist/g['vmin'])
        port=sh.get('port_fuel_price',sh['fuel_price'])*sh.get('port_aux',sh['aux'])
        residual=2*g['price']*g['main']*(item['speed']/g['design'])**3-g['price']*g['aux']+port
        multiplier=residual if ((residual>0 and abs(time-high)<1.e-6) or
                                (residual<0 and abs(time-low)<1.e-6)) else 0.
        fuel=dict(segments=[dict(g,time=time,speed=item['speed'])],raw_total_time_bounds=[low,high],
                  arrival=item['arrival'],multiplier=multiplier)
        for label,alias in [('SSE_cost','electricity_cost'),('anchoring_cost','anchorage_cost'),
                            ('berthing_fuel_cost','berthing_cost')]:
            if item.get(label,item[alias])!=item[alias]:raise ValueError('Inconsistent cost alias')
        rows.append(dict(item,lower_certificate=dict(fuel=fuel),
                         x_itq=[dict(t=t,q=q,value=1) for t,q in pairs],
                         y_itb=[dict(t=t,b=b,value=1) for t,b in berth],
                         gamma_it=gamma,SSE_hours=len(selected),SSE_periods=selected,
                         SSE_cost=item['electricity_cost'],anchoring_cost=item['anchorage_cost'],
                         berthing_fuel_cost=item['berthing_cost']))
    upper=r['upper_objective_vector']
    if isinstance(upper,list) and len(upper)==3:
        upper=dict(zip(('SSE_priority_delay','scrubber_priority_delay','all_delay'),upper))
    return dict(r,vessel_responses=rows,upper_objective_vector=upper)


def validate(raw, r, deadline=None):
    """Recompute the selected equations over the full discrete index domains."""
    d = raw["model_data"]
    ships, H, Q, B = d["ships"], d["H"], d["cranes"], len(d["berths"])
    if r.get("vessel_responses") and 'x_itq' not in r['vessel_responses'][0]:
        r=_sparse_port_rows(d,r)
    rs = r.get("vessel_responses",[])
    errors, peak, checks = [], 0., 0
    def le(a,b,name):
        nonlocal peak,checks
        checks += 1
        v = max(0.,a-b)
        peak = max(peak,v)
        if not math.isfinite(a) or not math.isfinite(b) or v > 1e-5:
            errors.append({"equation":name,"violation":v})
    def eq(a,b,name):
        le(abs(a-b),0.,name)
    def finite(x):
        if isinstance(x,float): return math.isfinite(x)
        if isinstance(x,dict): return all(finite(v) for v in x.values())
        if isinstance(x,(list,tuple)): return all(finite(v) for v in x)
        return True
    if not finite(r) or len(rs)!=len(ships) or sorted(x.get("ship",-1) for x in rs)!=list(range(len(ships))):
        return {"passed":False,"errors":["nonfinite or missing/duplicate ship witness"]}
    xs, ys = {}, {}
    for x in rs:
        check_deadline(deadline)
        i=x["ship"]
        if not isinstance(x["berth"],int) or not 0 <= x["berth"] < B:
            return {"passed":False,"errors":["invalid berth id"]}
        xx,yy={},{}
        for row in x["x_itq"]:
            t,q,v=row["t"],row["q"],row["value"]
            if not all(isinstance(z,int) for z in (t,q,v)) or not (0<=t<H and 1<=q<=Q and v in (0,1)) or (t,q) in xx:
                return {"passed":False,"errors":["invalid/duplicate x_itq"]}
            xx[t,q]=v
        for row in x["y_itb"]:
            t,b,v=row["t"],row["b"],row["value"]
            if not all(isinstance(z,int) for z in (t,b,v)) or not (0<=t<H and 0<=b<B and v in (0,1)) or (t,b) in yy:
                return {"passed":False,"errors":["invalid/duplicate y_itb"]}
            yy[t,b]=v
        if len(x["gamma_it"])!=H or any(g not in (0,1) for g in x["gamma_it"]):
            return {"passed":False,"errors":["invalid gamma binary domain"]}
        xs[i],ys[i]=xx,yy
    # Shared original selected rows (7), (8), (10), over EVERY t,q,b.
    for t in range(H):
        check_deadline(deadline)
        for b in range(B):
            le(sum(ys[i].get((t,b),0) for i in range(len(ships))),1,"(7) y occupancy")
        for q in range(1,Q+1):
            le(sum(xs[i].get((t,q),0) for i in range(len(ships))),1,"(8) same-q uniqueness")
        le(sum(q*xs[i].get((t,q),0) for i,sh in enumerate(ships)
               for q in range(sh["qmin"],sh["qmax"]+1)),Q,"(10) total cranes")
    upper=[0.,0.,0.]
    companies={}
    equation_rows=[]
    for x in rs:
        check_deadline(deadline)
        i=x["ship"];sh=ships[i];s=x["start"];end=x["departure"];arr=x["arrival"]
        xx,yy=xs[i],ys[i]
        le(0,s,"start nonnegative");le(s,end,"time order");le(end,H,"finite horizon")
        le(0,arr,"arrival nonnegative");le(arr,s,"(4) arrival <= start")
        eq(sum(yy.values()),1,"(6) one berth assignment")
        eq(sum(b*v for (t,b),v in yy.items()),x["berth"],"(9) assigned berth")
        for b in range(B):
            le(sh["length"]*sum(yy.get((t,b),0) for t in range(H)),d["berths"][b]["length"],"(5) assigned berth length/index repair")
        active=sum(xx.get((t,q),0) for t in range(H) for q in range(sh["qmin"],sh["qmax"]+1))
        cargo=d["eta"]*sum(q*xx.get((t,q),0) for t in range(H) for q in range(sh["qmin"],sh["qmax"]+1))
        le(s+active,end,"(11) work-slot count")
        eq(cargo,sh["cargo"],"(12) integer-slot cargo equality")
        for t in range(H):
            count=sum(xx.get((t,q),0) for q in range(sh["qmin"],sh["qmax"]+1))
            le((t+1)*count,end,"(13) slot completion")
            le(s,t*count+H*(1-count),"(14) slot start")
        # Evaluate every active source (15) pair. All inactive combinations
        # reduce to 0<=s or d<=H, both checked above.
        for other in rs:
            if other["ship"]==i: continue
            for (t,b),v in yy.items():
                if not v: continue
                for (tp,bp),vp in ys[other["ship"]].items():
                    if vp and b==bp and t<tp:
                        le(end,other["start"],"(15) chronological berth exclusion")
        fuel=x["lower_certificate"]["fuel"]
        rows=fuel["segments"]
        src=[g for g in fuel_segments(sh) if g["distance"]>0]
        if len(src)!=len(rows):
            errors.append({"equation":"all fuel segments included"}); continue
        for g,row in zip(src,rows):
            for key in ("distance","price","main","aux","design","v0","vmin","vmax"):
                eq(row[key],g[key],"original fuel parameter "+key)
        origin=sh["ETA"]-sum(g["distance"]/g["v0"] for g in src)
        taus=[g["distance"]/g["speed"] for g in rows]
        eq(arr,origin+sum(taus),"(35) arrival definition")
        low=max(-origin,sum(g["distance"]/g["vmax"] for g in src))
        high=min(s-origin,sum(g["distance"]/g["vmin"] for g in src))
        eq(fuel["raw_total_time_bounds"][0],low,"independent KKT lower time bound")
        eq(fuel["raw_total_time_bounds"][1],high,"independent KKT upper time bound")
        le(low,sum(taus),"full lower arrival/time domain")
        le(sum(taus),high,"full upper arrival/time domain")
        eq(fuel["arrival"],arr,"fuel/top-level arrival identity")
        lam=fuel["multiplier"]
        if lam>1e-8: eq(sum(taus),high,"KKT upper-time complementarity")
        if lam< -1e-8: eq(sum(taus),low,"KKT lower-time complementarity")
        port=sh.get("port_fuel_price",sh["fuel_price"])*sh.get("port_aux",sh["aux"])
        sailing=0.
        for g,tt in zip(rows,taus):
            le(g["vmin"],g["speed"],"(36) minimum speed")
            le(g["speed"],g["vmax"],"(36) maximum speed")
            eq(tt,g["time"],"sailing time")
            K=g["price"]*g["main"]*g["distance"]**3/g["design"]**3
            D=g["price"]*g["aux"]-port
            grad=-2*K/tt**3+D+lam
            lo,hi=g["distance"]/g["vmax"],g["distance"]/g["vmin"]
            if abs(hi-lo)<=1e-12: pass  # Fixed variable: both bound multipliers may be nonzero.
            elif tt<=lo+1e-8: le(0,grad,"KKT lower box sign")
            elif tt>=hi-1e-8: le(grad,0,"KKT upper box sign")
            else: eq(grad,0,"KKT interior stationarity")
            le(1e-12,6*K/tt**4,"strict convex lower objective")
            sailing+=g["price"]*(g["main"]*(g["speed"]/g["design"])**3+g["aux"])*tt
        eligible=[t for t in range(H) if s<=t<end and sh["SSE"] and d["berths"][x["berth"]]["SSE"]]
        selected=[t for t,g in enumerate(x["gamma_it"]) if g]
        for t in selected:
            if t not in eligible: errors.append({"equation":"(32)-(34) eligible full-hour gamma"})
        eq(sum(x["gamma_it"]),x["SSE_hours"],"(32)-(34) integer hour totals")
        if selected!=x["SSE_periods"]: errors.append({"equation":"gamma witness consistency"})
        h=len(selected)
        le(h,end-s,"nonnegative repaired berth-fuel duration")
        shore=sum(d["tariff"][t]*sh["power"] for t in selected)
        anch=port*(s-arr);berthfuel=port*(end-s-h)
        fee=sh["port_fee"]*(d["rebate"] if h>=d["rebate_threshold"] else 1)
        for key,val in (("sailing_cost",sailing),("SSE_cost",shore),("anchoring_cost",anch),
                        ("berthing_fuel_cost",berthfuel),("port_fee",fee)):
            eq(val,x[key],"(18)-(31) "+key)
            le(0,x[key],"nonnegative derived cost "+key)
        le(0,x["SSE_hours"],"nonnegative shore duration")
        le(0,s-arr,"nonnegative anchoring duration")
        le(0,end-s-h,"nonnegative berthing fuel duration")
        total=sailing+shore+anch+berthfuel+fee
        eq(total,x["total_cost"],"full lower objective")
        increments=sorted(d["tariff"][t]*sh["power"]-port for t in eligible)
        alternatives=[sum(increments[:k])+sh["port_fee"]*(d["rebate"] if k>=d["rebate_threshold"] else 1)
                      for k in range(min(len(increments),math.floor(end-s+1e-9))+1)]
        eq(total,sailing+port*(end-arr)+min(alternatives),"global full-hour gamma optimality")
        companies[sh["company"]]=companies.get(sh["company"],0.)+total
        late=sh["penalty"]*max(0,end-sh["due"])
        upper[0]+=sh["SSE"]*late;upper[1]+=sh["scrubber"]*late;upper[2]+=late
        equation_rows.append({"ship":i,"x_nonzeros":len(xx),"y_nonzeros":len(yy),
                              "gamma_nonzeros":h,"work_slot_count":active,
                              "cargo_recomputed":cargo,"start":s,"departure":end})
    objective=2*upper[0]+upper[1]+upper[2]
    eq(objective,r["objective"],"upper objective weight")
    eq(sum(companies.values()),r["conditional_lower_total"],"all company lower costs")
    for key, val in zip(("SSE_priority_delay","scrubber_priority_delay","all_delay"),upper):
        eq(val,r["upper_objective_vector"][key],"upper vector "+key)
    for k,v in companies.items():
        eq(v,float(r["conditional_lower_company_costs"].get(str(k),r["conditional_lower_company_costs"].get(k,math.nan))),"company cost")
    return {"passed":not errors,"objective_recomputed":objective,"complete_for_selected_tex":not errors,"errors":errors,"max_residual":peak,"checks":checks,
            "equation_witness":equation_rows,
            "scope":"All original discrete rows (4)-(16), full-hour binary gamma (32)-(34), original speed/arrival bounds, Fig2-corrected nonoverlapping fuel and global fixed-leader lower KKT/cardinality certificate."}


def solve(raw,time_limit=3600):
    started=time.monotonic();deadline=started+time_limit
    d=raw["model_data"];ships=d["ships"];ids=list(range(len(ships)))
    orders=[sorted(ids,key=lambda i:ships[i]["due"]),
            sorted(ids,key=lambda i:earliest_arrival(ships[i])),
            sorted(ids,key=lambda i:-ships[i]["penalty"]),
            sorted(ids,key=lambda i:ships[i]["cargo"]),
            sorted(ids,key=lambda i:-ships[i]["cargo"])]
    rng=random.Random(20420261020)
    for _ in range(50):
        order=ids[:];rng.shuffle(order);orders.append(order)
    best,tested,timed_out=None,0,False
    try:
        for order in orders:
            for variant in range(3):
                check_deadline(deadline)
                plan=construct(d,order,variant,deadline);tested+=1
                if plan is None: continue
                responses,upper,companies=[],[0.,0.,0.],{}
                for item in plan:
                    sh=ships[item["ship"]]
                    speed,arrival,response=lower_exact(sh,item["start"],item["departure"],
                                                       d["berths"][item["berth"]],d,deadline)
                    response.update(item,speed=speed,arrival=arrival);responses.append(response)
                    late=sh["penalty"]*max(0,item["departure"]-sh["due"])
                    upper[0]+=sh["SSE"]*late;upper[1]+=sh["scrubber"]*late;upper[2]+=late
                    companies[str(sh["company"])]=companies.get(str(sh["company"]),0.)+response["total_cost"]
                value=2*upper[0]+upper[1]+upper[2]
                result={"status":"feasible_heuristic","objective":value,"bound":None,"gap":None,
                        "vessel_responses":sorted(responses,key=lambda x:x["ship"]),
                        "upper_objective_vector":dict(zip(("SSE_priority_delay","scrubber_priority_delay","all_delay"),upper)),
                        "conditional_lower_company_costs":companies,
                        "conditional_lower_total":sum(companies.values()),
                        "full_bilevel_global_optimality_claimed":False,
                        "pareto_front_exhausted":False,"time_limit_seconds":time_limit,
                        "algorithm":"Gurobi-free integer-slot candidate list scheduling; original same-q exclusion and integer work equality; exact full-domain lower KKT and binary-hour response",
                        "seed":20420261020}
                result["complete_model_validation"]=validate(raw,result,deadline)
                if result["complete_model_validation"]["passed"] and (best is None or (value,sum(companies.values()))<(best["objective"],best["conditional_lower_total"])):
                    best=result
    except TimeoutError:
        timed_out=True
    if best is None:
        return {"status":"time_limit_no_incumbent" if timed_out else "no_feasible_candidate",
                "objective":None,"complete_model_validation":{"passed":False},
                "time_limit_seconds":time_limit,"runtime_seconds":time.monotonic()-started}
    best.update(candidates_tested=tested,runtime_seconds=time.monotonic()-started,
                monotonic_deadline_reached=timed_out,
                upper_zero_nonnegative_certificate=best["objective"]==0 and all(x["penalty"]>=0 for x in ships))
    return best


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("instance");parser.add_argument("--output",required=True)
    parser.add_argument("--time-limit",type=int,default=3600)
    args=parser.parse_args()
    with open(args.instance,encoding="utf-8") as f: result=solve(json.load(f),args.time_limit)
    with open(args.output,"w",encoding="utf-8") as f: json.dump(result,f,ensure_ascii=False,indent=2)
    print(json.dumps({"status":result["status"],"objective":result["objective"],
                      "passed":result["complete_model_validation"]["passed"]},ensure_ascii=False))

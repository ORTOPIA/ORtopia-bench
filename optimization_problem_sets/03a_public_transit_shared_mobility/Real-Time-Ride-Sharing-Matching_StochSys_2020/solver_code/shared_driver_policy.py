"""One nonanticipative driver pool with independently addressable passenger-type actions."""
def policy_market(count,periods,seed):
    import random,math
    if count<2 or periods<1:raise ValueError("Use at least two competing passenger types and one rate period")
    r=random.Random(seed)
    def parameter():
        a=r.randrange(1,count)
        while math.gcd(a,count)!=1:a=(a%max(1,count-1))+1
        return [a,r.randrange(count)]
    rates=[]
    for t in range(periods):
        rates.append(dict(start=4*t,end=4*t+4,
                    rate_order=parameter(),accept_order=parameter(),pickup_order=parameter(),
                    short_patience_order=parameter(),long_patience_order=parameter(),
                    supply_fraction=r.uniform(.72,.98),abandonment=0))
    return dict(shared_driver_market="dedicated-single-pool-affine-types-v1",
                passenger_count=count,passenger_label="p000_ followed by the decimal zero-based index, at least two digits",
                driver_types=["d000"],initial_drivers={"d000":r.randint(1,3)},reward_per_match=r.uniform(1.2,4.5),
                horizon=4*periods,periods=rates,audit_seed=1000000+100*seed)


def policy_axes(d,t):
    import numpy as np,math
    n=d["passenger_count"];p=d["periods"][t];idx=np.arange(n,dtype=np.int64)
    if (n<2 or d["driver_types"]!=["d000"] or d["initial_drivers"]["d000"]<1 or d["reward_per_match"]<=0
            or p["abandonment"]!=0 or p["start"]!=4*t or p["end"]!=4*t+4 or not .72<=p["supply_fraction"]<=.98):
        raise ValueError("Invalid shared driver pool or rate period")
    def vector(key,lo,span):
        a,b=p[key]
        if type(a)is not int or type(b)is not int or not 0<a<n or not 0<=b<n or math.gcd(a,n)!=1:
            raise ValueError("Passenger parameter order is not a bijection")
        return lo+span*(((idx*a+b)%n+.5)/n)
    rates=vector("rate_order",.8,1.)
    accept=vector("accept_order",.48,.30)
    pickup=vector("pickup_order",1.,1.)
    low=vector("short_patience_order",.2,.6);high=vector("long_patience_order",2.4,1.2)
    if np.any(low>=pickup) or np.any(pickup>=high):
        raise ValueError("The two patience outcomes must have positive probability on opposite sides of pickup")
    return dict(rates=rates,accept=accept,driver_rate=float(p["supply_fraction"]*(rates@accept)),pickup=pickup,
                low=low,high=high,duration=p["end"]-p["start"])


def policy_bits_encode(bits):
    import numpy as np,zlib,base64
    packed=np.packbits(np.asarray(bits,dtype=np.uint8),bitorder="little").tobytes()
    return base64.b64encode(zlib.compress(packed)).decode("ascii")


def policy_bits_decode(value,n):
    import numpy as np,zlib,base64
    if not isinstance(value,str):raise ValueError("Expected a base64 policy bit vector")
    size=(n+7)//8;stream=zlib.decompressobj()
    try:
        raw=stream.decompress(base64.b64decode(value,validate=True),size+1)
    except (ValueError,zlib.error) as exc:raise ValueError("Invalid compressed policy bits") from exc
    if len(raw)!=size or not stream.eof or stream.unused_data or (n%8 and raw[-1]>>(n%8)):
        raise ValueError("Policy vector has wrong length, trailing data or a nonzero padding bit")
    return np.unpackbits(np.frombuffer(raw,dtype=np.uint8),bitorder="little",count=n)


def policy_actions(d,policy):
    import numpy as np
    n=d["passenger_count"];driver=d["driver_types"][0]
    if not isinstance(policy,dict):raise ValueError("Missing submitted matching policy")
    if "when_stocked" in policy:
        if set(policy)!={"when_stocked","when_empty","driver_type","type_order"} or policy["driver_type"]!=driver or policy["type_order"]!="passenger_index_ascending":
            raise ValueError("Unrecognized driver, passenger order or incomplete policy")
        return policy_bits_decode(policy["when_stocked"],n),policy_bits_decode(policy["when_empty"],n)
    zero=np.zeros(n,dtype=np.uint8)
    # A bare map of passenger labels to ordered driver lists is the same
    # priority policy. Check every key and list through the canonical branch.
    if policy and all(isinstance(k,str) and k.startswith("p000_") for k in policy):
        policy={"priority":policy}
    if "priority" in policy or "recommend_if_available" in policy:
        priority="priority" in policy
        if priority:
            if policy.keys()-{"priority","name","if_empty"} or policy.get("name","priority")!="priority":
                raise ValueError("Conflicting or unsupported passenger priority fields")
        elif set(policy)!={"recommend_if_available","if_empty"}:
            raise ValueError("Expected only recommend_if_available and if_empty")
        # A ranking selects only among available drivers. An explicit
        # stockout action must agree, and a bit-vector belongs exclusively
        # to the when_stocked/when_empty representation above.
        empty_action=policy.get("if_empty",0)
        if empty_action!=driver and (type(empty_action) is not int or empty_action!=0):
            raise ValueError("Expected an integer zero for if_empty")
        names=policy["priority" if priority else "recommend_if_available"]
        if not isinstance(names,dict) or len(names)!=n:
            raise ValueError("Supply a complete rule for every passenger type")
        stocked=np.zeros(n,dtype=np.uint8)
        for j in range(n):
            key="p000_"+str(j).zfill(2)
            if key not in names:raise ValueError("Missing passenger priority or recommendation for "+key)
            v=names[key]
            if priority:
                if v!=[driver]:raise ValueError("Invalid one-pool priority")
                stocked[j]=1
            else:
                if v!=driver and not (type(v)is int and v==0):raise ValueError("Unknown recommended driver")
                stocked[j]=int(v==driver)
        if empty_action==driver:
            if stocked.any():
                # The shared market can exhaust its positive initial stock.
                # Use the same mathematical violation as the bit-vector form.
                raise ValueError("A reachable stockout cannot recommend the empty driver type")
            raise ValueError("The recommendation encoding requires if_empty=0")
        return stocked,zero
    name=policy.get("name")
    if name=="reject_all":
        if set(policy)!={"name"}:raise ValueError("Conflicting reject_all policy fields")
        return zero,zero
    if name in ("accept_positive_available","max_expected_immediate_reward"):
        if policy.keys()-{"name","driver_type"}:raise ValueError("Conflicting named matching policy fields")
        if policy.get("driver_type",driver)!=driver:raise ValueError("Unavailable driver type in matching policy")
        return np.ones(n,dtype=np.uint8),zero
    raise ValueError("Unsupported matching policy: supply complete passenger priorities, recommendations or stock-dependent vectors")


def policy_replay(d,axes,stocked,seed):
    """Superpose independent Poisson arrivals and apply inventory reflection in chronological order."""
    import numpy as np
    timed_rng=np.random.default_rng(seed)
    patience_rng=np.random.default_rng(seed+99991)
    inventory=d["initial_drivers"]["d000"];initial=inventory
    passengers=drivers=matches=rejections=eligible=lost_opt=0
    stocked_choices=0;zero_choices=0
    n=d["passenger_count"]
    for ax in axes:
        # Conditional on the type counts, the joint event labels are a uniform
        # permutation. Times within this constant-rate period do not affect actions.
        freq=timed_rng.poisson(ax["rates"]*ax["duration"])
        inflow=int(timed_rng.poisson(ax["driver_rate"]*ax["duration"]))
        total=int(freq.sum())+inflow
        events=np.empty(total,dtype=np.int32)
        events[:total-inflow]=np.repeat(np.arange(n,dtype=np.int32),freq)
        events[total-inflow:]=-1;timed_rng.shuffle(events)
        for offset in range(0,total,131072):
            window=events[offset:offset+131072];driver=window<0;human=~driver
            j=window[human]
            can=np.zeros(len(window),dtype=bool)
            # The recommendation at index u uses only the shifted inventory from
            # indices <u. The independent current patience sample never enters it.
            can[human]=patience_rng.random(len(j))<ax["accept"][j]
            enabled=np.zeros(len(window),dtype=bool);enabled[human]=stocked[j]
            continued=inventory+np.cumsum(driver.astype(np.int8)-(enabled&can).astype(np.int8))
            after=continued+np.maximum.accumulate(np.maximum(0,-continued))
            before=np.empty_like(after);before[0]=inventory;before[1:]=after[:-1]
            offered=enabled&(before>0)
            accepted=int((offered&can).sum());stocked_choices+=int((human&(before>0)).sum())
            zero_choices+=int((human&(before==0)).sum());rejections+=int((offered&~can).sum())
            # A second running prefix argument upper-bounds matches achievable by
            # ANY policy, including ones that choose different actions from this one.
            excess=(eligible-initial-drivers)+np.cumsum(can.astype(np.int8)-driver.astype(np.int8))
            lost_opt=max(lost_opt,int(excess.max(initial=0)))
            eligible+=int(can.sum());drivers+=int(driver.sum());matches+=accepted;passengers+=len(j)
            inventory=int(after[-1])
            if inventory!=initial+drivers-matches or inventory<0:raise AssertionError("Inventory balance")
    return dict(seed=seed,driver_arrivals=drivers,passenger_arrivals=passengers,eligible=eligible,matches=matches,
                stocked_passenger_decisions=stocked_choices,empty_passenger_decisions=zero_choices,
                impatient_rejections=rejections,prefix_cut_upper_bound=eligible-lost_opt,final_inventory=inventory,
                path_payoff=d["reward_per_match"]*matches)


def policy_check(d,candidate,replays=1):
    import numpy as np
    try:
        n=d["passenger_count"]
        if d.get("shared_driver_market")!="dedicated-single-pool-affine-types-v1" or d["horizon"]!=4*len(d["periods"]):
            raise ValueError("Invalid shared-pool model")
        if candidate.keys() & {"priority","recommend_if_available","if_empty","when_stocked","when_empty","name","driver_type","type_order"}:
            raise ValueError("Conflicting matching decisions outside the policy object")
        stocked,empty=policy_actions(d,candidate["policy"])
        # With positive initial stock, no abandonment and no stocked offers,
        # zero inventory is unreachable under this policy. Its counterfactual
        # action there does not violate the policy-dependent inventory rule.
        if empty.any() and stocked.any():raise ValueError("A reachable stockout cannot recommend the empty driver type")
        axes=[policy_axes(d,t) for t in range(len(d["periods"]))]
        audits=[policy_replay(d,axes,stocked,d["audit_seed"]+i) for i in range(replays)]
        opt=bool(stocked.all())
        if any(q["matches"]>q["prefix_cut_upper_bound"] or (opt and q["matches"]!=q["prefix_cut_upper_bound"]) for q in audits):
            raise ValueError("Policy exceeds or fails its claimed pathwise supply bound")
        # Each type can be the first event before the positive horizon. In that
        # same stocked state, offer and reject are independently feasible for
        # every type. These count policy decisions, not arrivals or rate entries.
        ax=axes[0];total=float(ax["rates"].sum()+ax["driver_rate"])
        min_prob=float(ax["rates"].min()/total*(-np.expm1(-ax["duration"]*total)))
        return dict(passed=True,variables=n,constraints=n,count_semantics="lower bounds for the full stochastic policy; one freely selectable stocked recommendation and one stockout restriction per type",
                 minimum_first_event_probability=min_prob,all_stocked_actions_independently_selectable=True,
                 shared_driver_pools=1,universal_optimal_policy=opt,replications=len(audits),first_path=audits[0],
                 minimum_stocked_decisions_on_audit_paths=min(q["stocked_passenger_decisions"] for q in audits),
                 maximum_stocked_decisions_on_audit_paths=max(q["stocked_passenger_decisions"] for q in audits),
                 method="reachable nonanticipative recommendations, stockout restrictions, independent patience and prefix-cut audit")
    except (KeyError,TypeError,ValueError,OverflowError) as exc:
        return dict(passed=False,error=str(exc),method="shared-driver policy feasibility")


def policy_solve(d,replays=32):
    import numpy as np,time
    begin=time.monotonic();n=d["passenger_count"]
    rule=dict(driver_type=d["driver_types"][0],type_order="passenger_index_ascending",
              when_stocked=policy_bits_encode(np.ones(n,dtype=np.uint8)),when_empty=policy_bits_encode(np.zeros(n,dtype=np.uint8)))
    checked=policy_check(d,{"policy":rule},replays)
    if not checked["passed"] or not checked["universal_optimal_policy"]:raise ValueError(checked)
    return dict(status="UniversalOptimalPolicy",objective_value=None,policy=rule,validation=checked,
             value_semantics="The terminal value is a random path payoff. Each eligible passenger offered an available driver attains the prefix supply upper bound on every path.",
             optimality_certificate="All passenger types compete for one homogeneous-reward driver pool. On each prefix, every policy loses at least eligible demand minus available cumulative supply. Offering whenever stocked attains the running maximum shortage without observing current patience.",
             solver_metadata=dict(method="original pathwise optimal-policy certificate",native_status="UniversalOptimalPolicy",
                                time_limit_seconds=3600,solve_wall_seconds=time.monotonic()-begin))

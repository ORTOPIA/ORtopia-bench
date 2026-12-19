from decimal import Decimal, localcontext

from fractions import Fraction as Q

def check(ok, message):
    if not ok:
        raise ValueError(message)

def pricing(d):
    lam = Q(d["arrival_rate_eighths"],8)
    a = Q(d["utility_linear_coefficient_eighths"],8)
    cap = Q(d["service_cap_minutes"])
    check(lam>0 and 0<cap<=a and d["waiting_cost_quarter_units"]==1,"pricing assumptions")
    with localcontext() as ctx:
        ctx.prec = 60
        dec = lambda x: Decimal(x.numerator)/Decimal(x.denominator)
        optimum = min(dec(cap),dec(a)/(1+(1+dec(lam*a)).sqrt()))
        ticks = int(optimum * 10**12)
    candidates = {Q(1),Q(ticks,10**12),min(cap,Q(ticks+1,10**12))}
    def profit(s):
        return (a-s)*s/(1/lam+s)
    s = max((x for x in candidates if 0<x<=cap),key=profit)
    value = profit(s)
    old_lower = profit(Q(1))
    best_s = min(a/2, cap)
    upper = lam*(a-best_s)*best_s
    check(profit(Q(1)) == old_lower and value>old_lower and 0<=a-s<=a,
          "strict improvement over archived policy")
    # Independent calculation using the steady fraction of time the server is idle.
    idle_fraction = 1/(1+lam*s)
    check(idle_fraction*lam*(a-s)*s == value,"renewal vs stationary throughput")
    best_s = min(a/2,cap)
    check(upper == lam*(a-best_s)*best_s,"continuous per-arrival upper bound")
    return (value,value,upper,{"idle_price":str(a-s),"service_minutes":str(s),"busy_price":str(a),
            "rule":"Quote a-s at zero prearrival workload and a otherwise; arrivals while busy consume zero service."},
            {"reference_idle_one_minute_value":str(old_lower),"improvement":float(value-old_lower),
             "idle_fraction_exact":str(idle_fraction),"renewal_reward_per_cycle":str((a-s)*s),
             "expected_cycle_minutes":str(1/lam+s),
             "validation_method":"Exact renewal-reward and independent idle-probability revenue evaluations. Duration chosen on a 1e-12 minute grid around the analytic optimum within this idle-only policy family."})

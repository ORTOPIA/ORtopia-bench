"""Feasibility checks for freshly generated instances."""

import math
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


def verify(d, a, s, instance, scratch):
    # The submitted shipment is independent of the damage realization. Local
    # purchases and shortage/holding variables adapt to every endpoint.
    n,t,e = d["sites"], d["items"], d["roads"]
    require(set(s) == {"opening","stock","flow","moment_price","delta"}, "Expected opening, stock, flow, moment_price and delta")
    op,stock,flow,lam,delta = (s[k].astype("f8") for k in ("opening","stock","flow","moment_price","delta"))
    require(op.shape == (n,) and stock.shape == (n,t) and flow.shape == (e,t)
            and lam.shape == a["mean"].shape and delta.size == 1, "Invalid robust certificate dimensions")
    require(((op == 0) | (op == 1)).all() and stock.min() >= 0 and flow.min() >= 0 and
            (stock@a["volume"] <= a["space"]*op+1e-7).all(), "Warehouse capacity exceeded")
    require((flow@a["handling"] <= np.minimum(a["road_lo"].min(axis=0),a["nominal"])+1e-7).all(),
            "A damage level prevents shipment")
    net = np.zeros_like(stock)
    for route,(orig,dest) in zip(flow,a["road"]):
        net[orig] += route
        net[dest] -= route

    def recourse(balance,limit):
        purchase = np.minimum(np.maximum(balance,0),limit)
        return purchase*a["buy"] + np.maximum(balance-purchase,0)*a["unmet"] + np.maximum(-balance,0)*a["hold"]

    # Unused endpoint coordinates still contribute their worst dual sign.
    adverse = np.maximum(0,-lam)
    worst = (flow*a["trans"]).sum()+adverse[:,n:].sum()
    for i in range(n):
        local = recourse(net[i]-stock[i],0.).sum()
        for level in range(d["disaster_levels"]):
            demand = slice(n+i*t,n+(i+1)*t)
            procurement = slice(n+n*t+i*t,n+n*t+(i+1)*t)
            survival = n+2*n*t+i
            y = lam[level]
            inactive = adverse[level,demand].sum()+adverse[level,procurement].sum()+adverse[level,survival]
            for a0,choice in enumerate(("rho_lo","rho_hi")):
                base = net[i] - stock[i]*a[choice][level,i]
                values = []
                for a1,request in enumerate(("demand_lo","demand_hi")):
                    for a2,capacity in enumerate(("procure_lo","procure_hi")):
                        cost = recourse(base+a[request][level,i],a[capacity][level,i])
                        values.append(cost-a1*y[demand]-a2*y[procurement])
                local = max(local,np.maximum.reduce(values).sum()-a0*y[survival]-y[i]-inactive)
        worst += local
    require(delta.item()+1e-7 >= worst, "Moment epigraph does not cover all damage states")
    return result(a["opening"]@op+(stock*a["acquire"]).sum()+(lam*a["mean"]).sum()+delta.item(),
                  "robust_static_shipment_upper_bound")

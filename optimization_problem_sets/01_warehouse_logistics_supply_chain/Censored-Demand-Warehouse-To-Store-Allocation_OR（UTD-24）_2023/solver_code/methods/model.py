from fractions import Fraction as F

import numpy as np

def require(ok, message):
    if not ok:
        raise ValueError(message)

def positive(x):
    return max(x, F(0))

def number(x):
    return {"fraction": str(x), "decimal": float(x)}

def interval(lo, hi):
    require(lo <= hi, "reversed interval")
    return {"lower": number(lo), "upper": number(hi)}

def uniform_put(y, l, r):
    return (positive(y-l)**2-positive(y-r)**2)/(2*(r-l))

def second_leftover(q, v, law):
    """E[((q-D1)^+ + v - D2)^+] under independent piecewise-uniform demands."""
    total = F(0)
    alternative = F(0)
    for l,r,m in law:
        cut = min(r, max(l,q))
        for a,b,n in law:
            # For x below q the second period starts with q-x+v; elsewhere it starts with v.
            def prim(x):
                return (positive(q+v-x-a)**3-positive(q+v-x-b)**3)/(6*(b-a))
            total += m*n/(r-l)*(prim(l)-prim(cut)+(r-cut)*uniform_put(v,a,b))
            # Independent exact Simpson integration of the piecewise quadratic conditional cost.
            knots = sorted({l,r,*[x for x in (q,q+v-a,q+v-b) if l<x<r]})
            def f(x):
                return uniform_put(positive(q-x)+v,a,b)
            for left,right in zip(knots,knots[1:]):
                alternative += m*n*(right-left)/(6*(r-l))*(f(left)+4*f((left+right)/2)+f(right))
    require(total == alternative, "second-period continuous inventory integration")
    return total

def solve15(a):
    N,W = a["stores"],a["warehouse_units"]
    require(a["periods"]==2 and W>0, "two-period warehouse")
    edge=[a["raw_support"][0],*[F(x+y,2) for x,y in zip(a["demand_labels"],a["demand_labels"][1:])],a["raw_support"][1]]
    laws=[]
    for low,weights in zip(a["low_mass_by_type"],a["high_weights"]):
        masses=[low,*[(1-low)*w for w in weights]]
        require(sum(masses)==1 and all(x>0 for x in masses) and min(np.diff(edge))>0,"density")
        laws.append(list(zip(edge,edge[1:],masses)))
    q=F(W,2*N)
    require(q>0 and 2*N*q==W,"pathwise warehouse balance")
    moments=[]
    for law in laws:
        mu=sum((l+r)*m/2 for l,r,m in law)
        L1=sum(m*uniform_put(q,l,r) for l,r,m in law)
        L2=second_leftover(q,q,law)
        moments.append((mu,L1,L2))
    envs=[]
    for k in (0,1):
        cost=a["disposal"]*W
        baseline=a["disposal"]*W
        total_demand=F(0)
        for i,(b,h,c) in enumerate(zip(a["shortage"],a["holding"],a["shipping"])):
            mu,L1,L2=moments[(i+k)%2]
            # Summing the two inventory balances: total lost demand = total demand - shipments + final stock.
            cost+=(c-a["disposal"])*2*q + b*(2*mu-2*q+L2) + h*(L1+L2)
            baseline+=2*b*mu
            total_demand+=2*mu
        lb=positive(total_demand-W)*min(a['shortage'])
        require(lb<=cost<=baseline,"policy cost vs capacity lower and zero-allocation cost")
        envs.append(dict(type_at_store_index=f"(zero_based_store_index+{k}) modulo 2",
                         cost=number(cost),zero_delivery_cost=number(baseline),
                         optimum_interval=interval(lb,cost),regret_interval=interval(F(0),cost-lb)))
    return dict(scope="Original (P) expected two-period cost for each of the two generated fixed continuous product laws; Definition 1 regret against the known-law oracle.",
                policy={"rule":"At both openings ship q units to every store; order-up-to = current inventory + q.",
                        "q":number(q),"opening_store_inventories":"zero, as in the generated instance",
                        "information":"Uses public W and N only. Same action for either profile, before demand."},
                environments=envs,proof="Independent continuous cell integrals with exact rationals, replicated by piecewise Simpson identities. Total shipments are exactly W on every path. Positive holding/shipping/disposal costs and capacity yield the original oracle lower bound.",
                scope_limit="Regret enclosed separately in each registered law; no optimal-learner, exact regret or DBS theorem claim.")

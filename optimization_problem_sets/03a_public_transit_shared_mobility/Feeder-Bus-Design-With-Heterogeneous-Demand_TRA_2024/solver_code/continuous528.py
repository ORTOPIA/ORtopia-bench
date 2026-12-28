"""Continuous P0528, fixed supplied vehicle capacity. Numerical proposal only.
All global bounds and control-domain checks are reproduced in certify528.py.
"""
import math
import numpy as np
from numpy.polynomial.legendre import leggauss

SCOPE = "continuous_spatial_design_fixed_capacity"
BASIS = "tensor_Bernstein_coefficients_x_over_L_y_over_W"
REP = "local_power_series_and_analytic_stop_spacing_v1"


def continuous_instance(parameters, ident, seed):
    return dict(id=ident, seed=seed, scope=SCOPE, parameters=parameters,
                demand_encoding=BASIS, optimization_direction="min",
                decisions={
                    "S_I(x)": "positive integrable real line spacing (km)",
                    "H_Ip(x)": "positive integrable real collection headway (hours)",
                    "H_Id(x)": "positive integrable real distribution headway (hours)",
                    "B(x,y)": "positive integrable real stop spacing (km)"},
                domain="x in [0,L], y in [0,W], constraints (15c)-(15f) at every x",
                objective="Equations (1)-(15), (D1)-(D2). Integrate area terms over the full rectangle.",
                variables="function_space", constraints="pointwise")


def basis(u, degree):
    return np.stack([math.comb(degree, i)*u**i*(1-u)**(degree-i)
                     for i in range(degree+1)], axis=-1)


def controls(params, x, order=48):
    """Evaluate the interior optimizer at normalized x coordinates.
    Stationarity gives a S = b h + c g and h/g=sqrt((c+eS)/(b+dS)).
    Only a scalar root for S remains. The proof checks interiority separately.
    """
    p = params
    x = np.atleast_1d(np.asarray(x, dtype=float))
    L, W = p['region_length'], p['region_width']
    tau, ta, tb = p['fixed_stop_time'], p['alighting_time'], p['boarding_time']
    K, theta = p['bus_capacity'], p['value_of_time']
    rates = p['capacity_rate_coefficients']
    bus = (rates['a_m'] + rates['b_m']*K)/theta + rates['c_m']
    km = (rates['a_v'] + rates['b_v']*K)/theta
    prof = []
    for key in ('collection_demand', 'distribution_demand'):
        net = np.asarray(p[key])
        prof.append(basis(x, len(net)-1) @ net)
    P, D = [W*row.mean(axis=1) for row in prof]
    a = (P+D)/(4*p['walking_speed']) + tb*p['trunk_headway']*D**2/2
    b, c = P/2, D/2
    d, e = (ta+tb)*P**2/2, ta*D**2/2
    r = (km+bus/p['bus_cruise_speed'])*(W+L*x)
    k = bus*tau
    y, weight = leggauss(order)
    y = (1+y)/2
    net = sum(prof)
    m = net.shape[1]
    tail = np.column_stack((np.cumsum(net[:, ::-1], axis=1)[:, ::-1], np.zeros(len(x))))
    M = (net @ basis(y, m-1).T)/(4*p['walking_speed'])
    N = tau*W/m*(tail @ basis(y, m).T)
    low, high = np.zeros_like(x), np.ones_like(x)*L
    for _ in range(60):
        s = (low+high)/2
        t = np.sqrt((c+e*s)/(b+d*s))
        g = a*s/(b*t+c)
        h = t*g
        f = (1/h+1/g)/s
        q = r+k*W/2*(np.sqrt(M/(N+k*f[:, None])) @ weight)
        positive = (b+d*s)*s*h*h > q
        low = np.where(positive, low, s)
        high = np.where(positive, s, high)
    return np.column_stack((s,h,g))


def propose(instance, panels=32, degree=7):
    # Local polynomials describe a feasible incumbent. The dual bound
    # below it is over ALL positive integrable controls.
    nodes = np.cos(np.pi*np.arange(degree+1)/degree)
    x = (2*np.arange(panels)[:, None]+1+nodes)/(2*panels)
    vals = controls(instance["parameters"], x.ravel()).reshape(panels, degree+1, 3)
    coeff = np.linalg.solve(np.vander(nodes, increasing=True)[None, :, :], vals)
    rows = [[[format(v, ".18g") for v in col] for col in part.T] for part in coeff]
    return dict(representation=REP, panels=rows, order=["S_I","H_Ip","H_Id"],
                coordinate="t=2*n*x/L-2*i-1, i=min(floor(n*x/L),n-1), ascending coefficients",
                stop_rule="sqrt((tau0*tail+bus*tau0*(1/H_Ip+1/H_Id)/S_I)/M)")


def design(instance, x, y, witness=None):
    """At physical (x,y), evaluate the exact optimizer numerically or a stored incumbent."""
    p = instance["parameters"]
    u, v = x/p["region_length"], y/p["region_width"]
    if not (0 <= u <= 1 and 0 <= v <= 1):
        raise ValueError("Outside the service rectangle")
    if witness is None:
        S, h, g = controls(p, [u], 80)[0]
    else:
        n = len(witness["panels"])
        i = min(int(n*u), n-1)
        S,h,g = [np.polynomial.polynomial.polyval(2*n*u-2*i-1,np.asarray(z,float))
                 for z in witness["panels"][i]]
    rate = p["capacity_rate_coefficients"]
    bus = (rate["a_m"]+rate["b_m"]*p["bus_capacity"])/p["value_of_time"]+rate["c_m"]
    net = np.array(p["collection_demand"])+np.array(p["distribution_demand"])
    profile = basis(u,len(net)-1) @ net
    M = (profile @ basis(v,len(profile)-1))/(4*p["walking_speed"])
    tail = np.r_[np.cumsum(profile[::-1])[::-1],0] @ basis(v,len(profile))
    tail *= p["region_width"]/len(profile)
    B = math.sqrt(p["fixed_stop_time"]*(tail+bus*(1/h+1/g)/S)/M)
    return tuple(map(float,(S,h,g,B)))


def solve(instance):
    from certify528 import certificate, OPTIMIZER
    w = propose(instance)
    proof = certificate(instance,w)
    return dict(sense="min",scope=SCOPE,claim="certified_global_interval",
                value=proof["upper_bound"],lower_bound=proof["lower_bound"],
                upper_bound=proof["upper_bound"],proof=proof,witness=w,optimizer=OPTIMIZER)

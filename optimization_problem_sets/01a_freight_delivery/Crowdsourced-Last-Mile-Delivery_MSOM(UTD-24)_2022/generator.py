import random, math
import numpy as np
SCALES = {"small": (3, 2, 3), "medium": (8, 4, 5), "large": (18, 7, 8)}
def service_coefficients(data):
    n=data["N"];T=data["tau_m"];q=data["q"];m=data["m"]
    if m!=n*T or min(n,q,T)<1:raise ValueError("Batch shape")
    ma=np.asarray(data["mu_i_a"]);sa=np.asarray(data["sigma_i_a"])
    ms=np.asarray(data["mu_i_s"]).reshape(m,q);ss=np.asarray(data["sigma_i_s"]).reshape(m,q)
    speed=np.asarray(data["v_j"]);g=np.asarray([data["j_i"][str(j+1)] for j in range(n)])-1
    if (ma.shape!=(m*q,) or sa.shape!=ma.shape or speed.shape!=(m,) or
        g.shape!=(n,T) or np.any(np.sort(g.ravel())!=np.arange(m)) or
        np.any(np.sort(g//n,axis=1)!=np.arange(T)) or any(data["a_j"][str(j+1)]!=j//n for j in range(n,m))):
        raise ValueError("Source index sets")
    costs=data["beta"]*math.sqrt(q+1)/speed
    v=ms.sum(axis=1);sq=(ss**2).sum(axis=1);gs=data["gamma_s"];ga=data["gamma_a"]
    C=float((costs.sum()+v.sum()+gs*np.sqrt(np.sum(sq[g],axis=1)).sum())/(m*q))
    R=float((v.sum()+costs.sum())/(n*ma.sum()))
    K=float((sum(data["mu_k_top_N"])+data["gamma_k"]*math.sqrt(n)*data["sigma_k"])/n)
    A=[ma.reshape(m,q)[:,1:].sum(axis=1)+ga*np.sqrt((sa.reshape(m,q)[:,1:]**2).sum(axis=1))]
    B=[v+gs*np.sqrt(sq)+costs]
    def cumulative(x):return np.concatenate((np.zeros((1,n)),np.cumsum(x.reshape(T,n),axis=0)),axis=0)
    service=cumulative(v+costs);variances=cumulative(sq)
    arrivals=np.r_[0.,np.cumsum(ma)];arrival_variance=np.r_[0.,np.cumsum(sa*sa)]
    for lag in range(1,T):
        j=np.arange(lag*n,m)
        lower=(j+1-lag*n)*q;upper=j*q+1
        A.append(-(arrivals[upper]-arrivals[lower])+ga*np.sqrt(np.maximum(0,arrival_variance[upper]-arrival_variance[lower])))
        B.append(((service[lag+1:]-service[:T-lag])+gs*np.sqrt(np.maximum(0,variances[lag+1:]-variances[:T-lag]))).ravel())
    return C,R,K,np.concatenate(A),np.concatenate(B)


def generate(seed, scale="large"):
    r = random.Random(int(seed))
    drivers, rounds, batch_size = SCALES[scale]
    rng = r
    m = drivers * rounds
    orders = m * batch_size
    for attempt in range(256):

        data = {
            "q": batch_size, "N": drivers, "tau_m": rounds, "m": m,
            "beta": rng.uniform(.35, .65), "gamma_a": rng.uniform(.15, .45),
            "gamma_s": rng.uniform(.2, .48), "gamma_k": rng.uniform(.18, .38),
            "sigma_k": rng.uniform(.08, .13), "c_T": rng.uniform(2.2, 4.7),
            "v_j": [rng.uniform(1.5, 2.6) for _ in range(m)],
            "mu_i_s": [rng.uniform(.17, .26) for _ in range(orders)],
            "mu_k_top_N": sorted(rng.uniform(.4, .72) for _ in range(drivers)),
            "j_i": {str(h): [] for h in range(1, drivers + 1)},
            "a_j": {str(j): (j - 1) // drivers for j in range(drivers + 1, m + 1)},
        }
        data["sigma_i_s"] = [rng.uniform(.07, .16) * s for s in data["mu_i_s"]]
        for r in range(rounds):
            batches = list(range(r * drivers + 1, (r + 1) * drivers + 1))
            rng.shuffle(batches)
            for h, j in enumerate(batches, 1):
                data["j_i"][str(h)].append(j)

        pace = rng.uniform(.19,.36)/drivers
        data["mu_i_a"] = [pace*rng.uniform(.77,1.24) for _ in range(orders)]
        data["sigma_i_a"] = [rng.uniform(.06,.18)*a for a in data["mu_i_a"]]
        data["epsilon"] = rng.uniform(.06,.32)
        data["alpha"] = batch_size*rng.uniform(.39,.82)
        _,R,K,A,B = service_coefficients(data)
        grid = np.linspace(.01,.99,99)
        mask = (A[:,None]/grid+B[:,None]<=data["alpha"]).all(0)
        limit = (1-data["epsilon"])/R
        if (mask & (grid<=limit)).sum()>=2 and (mask & (grid>limit)).any():
            return data, {}
    raise RuntimeError("No feasible sample")


PROBLEM = "P0004"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])

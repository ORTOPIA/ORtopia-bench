"""Private replay of the generated pricing rule and its raw covariance releases."""

import math
import numpy as np


def replay(d, prices, oracle, variant):
    T, n0, dim = d["periods"], d["exploration_periods"], d["dimension"]
    contexts, theta = oracle["contexts"], oracle["theta"]
    if contexts.shape != (T,dim) or theta.shape != (dim,) or np.linalg.norm(theta) > 1 or len(oracle["streams"]) != 4:
        raise ArithmeticError("Incorrect oracle dimensions")
    explore, demand, covariances, mle_noise = [np.random.default_rng(int(x)) for x in oracle["streams"]]
    zeta, rho, gamma = d["zeta"], d["ridge"], d["gamma"]
    support, probs = np.array(d["support"]), np.array(d["base_mass"])
    m, calls, limit = (T-1).bit_length(), 0, d["mle_cap"]
    delta = d["delta_cov"]/(2*m)
    epsilon = d["epsilon_cov"]/(2*m*math.log(1/delta))
    sigma = math.sqrt(2*math.log(1.25/delta))/epsilon
    mle_delta = d["delta_mle"]/(2*limit)
    mle_eps = d["epsilon_mle"]/(2*math.sqrt(2*limit*math.log(1/mle_delta)))
    ridge = max(rho,2*d["K"]*d["G"]/mle_eps)
    noise_sd = (d["B_Y"]+1)*d["G"]*math.sqrt(8*math.log(2/mle_delta)+4*mle_eps)/mle_eps
    features = np.empty((T,dim))
    outcomes = np.empty(T)
    revenue = 0.
    estimate = np.zeros(dim)
    covariance = rho*np.eye(dim)
    last_release = covariance.copy()
    determinant = np.linalg.det(covariance)
    inverse = np.linalg.inv(covariance)
    nodes = np.zeros((m,dim,dim))
    tri = np.triu_indices(dim)

    def law(index):
        mass = np.exp(zeta*index[...,None]*support)*probs
        return mass/mass.sum(axis=-1,keepdims=True)

    def fit(stop):
        # Check the constrained private likelihood solution by its projected
        # first-order residual. No clipping of covariance or redrawing of noise.
        from scipy.optimize import minimize
        from scipy.special import logsumexp
        x = features[:stop]
        linear = mle_noise.normal(0,noise_sd,dim)-zeta*(outcomes[:stop]@x)
        def value_grad(w):
            index = x@w
            weighted = zeta*index[:,None]*support + np.log(probs)
            lse = logsumexp(weighted,axis=1)
            means = np.exp(weighted-lse[:,None])@support
            return ((lse.sum()+linear@w+ridge*(w@w)/2)/stop,
                    (zeta*(means@x)+linear+ridge*w)/stop)
        constraint = dict(type="ineq",fun=lambda w:4-w@w,jac=lambda w:-2*w)
        fitted = minimize(value_grad, estimate, jac=True, constraints=[constraint],
                          method="SLSQP",options={"ftol":1e-13,"maxiter":250})
        w = fitted.x
        projected = w-value_grad(w)[1]
        projected *= min(1.,2/max(1e-12,np.linalg.norm(projected)))
        if (not np.isfinite(w).all() or np.linalg.norm(w)>2+1e-7 or
                np.linalg.norm(projected-w)>1e-5):
            raise ArithmeticError("Private likelihood could not be certified")
        return w

    for start in range(0,T,2048):
        end = min(start+2048,T)
        block = end-start
        # Independent upper triangle per binary-tree record, mirrored once.
        raw = np.empty((block,dim,dim))
        raw[:,tri[0],tri[1]] = covariances.normal(0,sigma,(block,len(tri[0])))
        raw[:,tri[1],tri[0]] = raw[:,tri[0],tri[1]]
        noise = np.zeros_like(raw)
        ids = np.arange(start+1,end+1)
        for level in range(m):
            parent = ids & ~((1<<level)-1)
            live = (parent & (1<<level)) != 0
            here = live & (parent>start)
            noise[here] += raw[parent[here]-start-1]
            noise[live & ~here] += nodes[level]
            if live[-1] and parent[-1]>start:
                nodes[level] = raw[parent[-1]-start-1]
        t = start
        while t < end:
            boundary = min(n0,end) if t < n0 else end
            z = contexts[t:boundary].astype(float)/1024
            x = z.copy()
            x[:,1:] *= .44/math.sqrt(dim-1)
            if t < n0:
                x[:,0] *= .8
                chosen = explore.random(len(z))
            else:
                if calls < limit and np.linalg.det(last_release) > 2*determinant:
                    np.linalg.cholesky(last_release)
                    inverse = np.linalg.inv(last_release)
                    determinant = np.linalg.det(last_release)
                    # For fixed features the largest maximizing price is one
                    # for every finite fitted parameter and valid covariance.
                    if variant==1:
                        estimate = fit(t)
                    calls += 1
                switch = 3+(z[:,1]>-.3).astype(int)+(z[:,1]>.4)
                band = np.arange(7)
                first = np.clip(.73+.18*z[:,0,None]-.085*band-.59*np.maximum(0,band-switch[:,None]+1),-.87,.87)
                if variant==0:
                    chosen = np.ones(len(z))
                    x[:,0] = first[:,-1]
                else:
                    indices = (x[:,1:]@estimate[1:])[:,None] + first*estimate[0]
                    v = ((x[:,1:]@inverse[1:,1:])*x[:,1:]).sum(axis=1)
                    norm2 = v[:,None] + 2*first*(x[:,1:]@inverse[1:,0])[:,None]+first**2*inverse[0,0]
                    if (norm2 < -1e-10).any():
                        raise ArithmeticError("Invalid covariance release")
                    score = np.minimum(1.,prices*(law(indices)@support)+gamma*np.sqrt(np.maximum(0.,norm2)))
                    selected = 6-np.argmax(score[:,::-1],axis=1)
                    chosen = prices[selected]
                    x[:,0] = first[np.arange(len(z)),selected]
            # Release after observation t is used only by t+1.
            totals = covariance + np.cumsum(x[:,:,None]*x[:,None,:],axis=0)
            releases = totals+noise[t-start:boundary-start]
            use = len(z)
            if t >= n0 and calls < limit:
                triggers = np.flatnonzero(np.linalg.det(releases)>2*determinant)
                if triggers.size:
                    use = 1+int(triggers[0])
            last_release = releases[use-1]
            covariance = totals[use-1]
            features[t:t+use] = x[:use]
            cdf = law(x[:use]@theta).cumsum(axis=1)
            observations = support[(demand.random(use)[:,None] > cdf[:,:-1]).sum(axis=1)]
            outcomes[t:t+use] = observations
            revenue += chosen[:use]@observations
            t += use
    return float(revenue)

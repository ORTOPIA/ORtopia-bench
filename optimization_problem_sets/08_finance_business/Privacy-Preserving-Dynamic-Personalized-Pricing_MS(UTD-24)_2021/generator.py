"""P0498 finite-support natural exponential family, private contexts and raw covariance tree."""
import math
import numpy as np

PROBLEM="P0498"
EXTENSION=True
SCOPE="Algorithm 1 with two explicitly separated interpretations"
DIFFERENCE=("The fixed-feature largest maximizer and the candidate-price variant are tested separately. "
            "The latter uses conditionally centered noise. Neither projects the Gaussian covariance. "
            "No unconditional privacy guarantee is inferred from replay.")
RETIRED_OPTIONS={}

def _draw(rng,smoke,medium=False):
    T,T0,D,rho,limit=(257,40,5,6.,4) if smoke else (8192,128,7,48.,8) if medium else (1_012_041,4096,9,480.,15)
    k=int(rng.integers(3,9))
    support=np.r_[0.,np.sort(rng.uniform(.08,.92,k-2)),1.]
    weights=rng.uniform(.45,1.25,k)
    weights[[0,-1]]+=1.8
    weights/=weights.sum()
    zeta=float(rng.uniform(1.8,3.5))
    # Bound f' on [-2,2]. The derivative of log p_i has magnitude <= zeta.
    # Every point is within 1/128 of a grid point.
    p=weights*np.exp(zeta*np.linspace(-2,2,257)[:,None]*support)
    p/=p.sum(axis=1,keepdims=True)
    lower=zeta*np.min(p[:,0]*p[:,-1])*math.exp(-2*zeta/128)
    K=math.ceil(max(1,zeta/4,1/lower))+1
    m=math.ceil(math.log2(T))
    delta=1.e-5
    local_delta=delta/(2*m)
    # Calibrate the model parameter epsilon_1 for a small risk of undefined
    # original histories. This can give very weak privacy, made explicit here.
    bad=1.e-8
    z=math.sqrt(2*m*math.log(2*(T-1)*D*D/bad))
    sigma=.9*rho/(D*z)
    epsilon=2*m*math.log(1/local_delta)*math.sqrt(2*math.log(1.25/local_delta))/sigma
    d=dict(periods=T,exploration_periods=T0,dimension=D,ridge=rho,mle_cap=limit,
           epsilon_cov=epsilon,delta_cov=delta,epsilon_mle=32.,delta_mle=delta,gamma=.16,
           covariance_failure_bound=bad,B_Y=1.,s=.5,K=K,G=4.,zeta=zeta,
           support=support.tolist(),base_mass=weights.tolist(),
           feature="Seven right-closed price bands. Exploration contexts have price-independent features. See design() in generator.py.",
           observation_model="Finite exponential tilt, m(z)=log(sum_j base_mass[j]*exp(zeta*support[j]*z))/zeta. h(y_j)=log(base_mass[j]).",
           release="One raw Gaussian covariance tree, upper triangle independent. Use R[n-1]. No clipping, projection, re-drawing or doubled variance.",
           disclosure="Research calibration only. Large epsilon can provide weak privacy. The private context table, latent parameters, random streams and realized history must not be disclosed.",
           stress_budget=dict(epsilon_cov=4.,epsilon_mle=3.),
           modes=["printed_fixed_feature","candidate_price_extension"])
    return d,dict(price_ends=np.array([.32,.49,.64,.76,.86,.94,1.])+np.r_[rng.uniform(-.012,.012,6),0.])

def design(x,explore):
    z=x.astype(float)/1024.
    X=np.broadcast_to(z,(7,len(z))).copy()
    X[:,1:]*=.44/math.sqrt(len(z)-1)
    if explore:
        X[:,0]=.8*z[0]
    else:
        switch=3+int(z[1]>-.3)+int(z[1]>.4)
        j=np.arange(7)
        X[:,0]=np.clip(.73+.18*z[0]-.085*j-.59*np.maximum(0,j-switch+1),-.87,.87)
    return X

def tilt(z,d):
    a=np.asarray(d['support']);w=np.asarray(d['base_mass'])
    u=w*np.exp(d['zeta']*np.asarray(z)[...,None]*a)
    return u/u.sum(axis=-1,keepdims=True)

def generate_oracle(secret_rng,d,a):
    D=d["dimension"]
    v=secret_rng.normal(size=D-1)
    theta=np.r_[secret_rng.uniform(.71,.87),v/np.linalg.norm(v)*secret_rng.uniform(.2,.42)]
    return dict(theta=theta,contexts=secret_rng.integers(-1024,1025,(d['periods'],D),dtype='i2'),
                streams=secret_rng.integers(0,2**63-1,size=4,dtype="i8"))

def structure(d,a):
    return dict(active=0<d['exploration_periods']<d['periods']/2,
                full_range=np.all(np.diff(a['price_ends'])>0) and a['price_ends'][-1]==1.,
                tilt=len(d['support'])>=3 and min(d['base_mass'])>0,
                privacy_interface=set(a)=={'price_ends'})

def _shared():
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    return shared


def _model():
    from types import SimpleNamespace

    return SimpleNamespace(**globals())


def generate(seed, scale="large", *, size=None):
    """Generate and validate a fresh input. Returns the description and its numeric arrays."""
    return _shared().generate(_model(), seed, scale, size=size)


if __name__ == "__main__":
    _shared().main(_model())



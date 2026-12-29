"""Continuous law (19). The observation and exercise calendar is not a state grid."""
import numpy as np

def generate(seed, scale="large"):
    rng=np.random.default_rng(seed)
    def cir(k,t,s):
        # Random CIR laws in the positive boundary regime.
        speed=k*rng.uniform(.9,1.1)
        level=t*rng.uniform(.9,1.1)
        vol=s*rng.uniform(.85,1.10)
        if 2*speed*level<=vol**2:raise ArithmeticError('Feller inequality')
        return dict(kappa=speed,level=level,sigma=vol,initial=t)
    return dict(problem='P0534',seed=seed,scale=scale,T=100,delta=.01,
        reference='mathematical_model.tex (19), observed stock/variance/rate, risk-neutral diffusion',
        initial_stock=100.,strike=rng.uniform(89,111),variance=cir(1.58,.04,.2),rate=cir(.26,.04,.08),
        rho_sv=rng.uniform(-.68,.57),rho_sr=0.,rho_vr=0.,
        exercise='Every observation including 0 and maturity, at most once, current and past observations only.',
        discount='exp(-delta*sum(r[0:t]))',dividend_dates=[25,50,75,100],dividend_fraction=.01,
        convention='Jump uses the pre-dividend price. Observe the ex-dividend price at that date.',
        diagnostic_paths={'small':1024,'medium':2048,'large':4096}[scale]),{}

def transition(p,h):
    k,theta,sigma=p['kappa'],p['level'],p['sigma']
    decay=np.exp(-k*h)
    c=-sigma**2*np.expm1(-k*h)/(4*k)
    df=4*k*theta/sigma**2
    return decay,c,df

def cir_step(x,par,rng):
    decay,c,df=par
    return c*rng.noncentral_chisquare(df,decay*x/c)

def stock_increment(a,b,h,p,rho):
    """Conditional-mean correction for trapezoid integral. Independent Gaussian part added outside."""
    s=rho/p['sigma'];k=p['kappa']
    integral=.5*h*(a+b)
    cross=s*(b-a-k*p['level']*h+k*integral)
    e,c,df=transition(p,h)
    t=k*s-.5*rho*rho
    u=s+.5*h*t
    D=1-2*c*u
    assert D>0
    logmean=-s*(a+k*p['level']*h)+t*h*.5*a-.5*df*np.log(D)+u*e*a/D
    return cross-.5*integral-logmean,integral

def path_pairs(d,rng,n,substeps=4):
    """Yield coupled refinements. Caller controls path count and even substep count.
    No realized future shocks are part of an instance or policy input.
    """
    if substeps<2 or substeps%2:raise ValueError('positive even refinement')
    dt=d['delta']; h=dt/substeps
    p=d['variance'];q=d['rate'];rho=d['rho_sv']
    pv=transition(p,h);pr=transition(q,h)
    v=np.full(n,p['initial']);r=np.full(n,q['initial'])
    stocks=np.full((2,n),d['initial_stock'])
    integrated=np.zeros((2,n));disc=np.ones(n)
    yield 0,stocks.copy(),v.copy(),r.copy(),disc.copy(),integrated.copy()
    for t in range(1,d['T']+1):
        disc*=np.exp(-r*dt)
        X=np.zeros((2,n));I=np.zeros_like(X);R=np.zeros_like(X)
        for j in range(substeps):
            if not j%2:v0,r0=v,r
            vn=cir_step(v,pv,rng);rn=cir_step(r,pr,rng)
            f,z=stock_increment(v,vn,h,p,rho)
            X[1]+=f;I[1]+=z;R[1]+=.5*h*(r+rn)
            if j%2:
                f,z=stock_increment(v0,vn,2*h,p,rho)
                X[0]+=f;I[0]+=z;R[0]+=h*(r0+rn)
            v,r=vn,rn
        shocks=rng.standard_normal(n)
        stocks*=np.exp(R+X+np.sqrt((1-rho**2)*I)*shocks)
        integrated+=R
        if t in d['dividend_dates']:stocks*=1-d['dividend_fraction']
        yield t,stocks.copy(),v.copy(),r.copy(),disc.copy(),integrated.copy()


PROBLEM = "P0534"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    if "--case" in sys.argv or "--all" in sys.argv:
        # Published finite cases use their registered construction and seed inputs.
        sys.path.insert(0, str(Path(__file__).resolve().parent / "solver_code"))
        import runtime
        runtime.main("generate")
        raise SystemExit(0)
    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])

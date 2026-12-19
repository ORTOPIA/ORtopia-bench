"""Interval verification of a joint-bound Section 7 optimum for a Brownian band.

The input witness only selects a center and a candidate active set. Existence of
an admissible exact root is proved anew over the primary input decimals.
"""
from fractions import Fraction as F
from contextvars import ContextVar

from .brownian_band_certificate import Interval,box,exp_nonpositive,objective,outward,rational

BITS=ContextVar("brownian_certificate_bits",default=160)


def rounded(x):
    return outward(x,1<<BITS.get())


class Jet:
    def __init__(self,value,grad=None):
        self.v=box(value)
        self.g=grad if grad is not None else [box(0)]*3

    def __add__(self,other):
        y=jet(other)
        return Jet(rounded(self.v+y.v),[rounded(a+b) for a,b in zip(self.g,y.g)])

    __radd__=__add__

    def __neg__(self):
        return Jet(-self.v,[-a for a in self.g])

    def __sub__(self,y):
        return self+-jet(y)

    def __rsub__(self,x):
        return jet(x)+-self

    def __mul__(self,y):
        y=jet(y)
        return Jet(rounded(self.v*y.v),[rounded(a*y.v+self.v*b) for a,b in zip(self.g,y.g)])

    __rmul__=__mul__

    def __truediv__(self,y):
        y=jet(y)
        val=rounded(self.v/y.v)
        return Jet(val,[rounded((a-val*b)/y.v) for a,b in zip(self.g,y.g)])

    def __rtruediv__(self,x):
        return jet(x)/self


def jet(x):
    return x if isinstance(x,Jet) else Jet(x)


def exp_value(x):
    def point(z):
        return exp_nonpositive(z,BITS.get()) if z<=0 else box(1)/exp_nonpositive(-z,BITS.get())
    return Interval(point(x.lo).lo,point(x.hi).hi)


def exponential(x):
    x=jet(x)
    val=rounded(exp_value(x.v))
    return Jet(val,[rounded(val*a) for a in x.g])


def coordinates(data,active,values):
    u_active,d_active,M_active=active
    X,Y,Z=values
    q,eta=(jet(data["u"]),X) if u_active else (X,jet(0))
    s,tau=(jet(data["d"]),Y) if d_active else (Y,jet(0))
    gap,lam=(data["M"]-q-s,Z) if M_active else (Z,jet(0))
    return q,s,gap,lam,eta,tau


def system(data,active,values):
    args=[Jet(v,[box(int(i==j)) for j in range(3)]) for i,v in enumerate(values)]
    q,s,gap,lam,eta,tau=coordinates(data,active,args)
    Q=q+gap
    v,mu,h=data["sigma_squared"],data["mu"],data["h"]
    c=data["k"]+eta+data["ell"]+tau
    netK=data["K"]-eta*data["u"]
    netL=data["L"]-tau*data["d"]
    equal_resets = data["k"]==data["ell"]==0 and not any(active[:2])
    # With zero adjusted unit costs, Delta=0 satisfies the second equation
    # identically. Enforce that exact solution, preserving the paper's q=Q case.
    if mu==0:
        return [netL-h*s*s*s/(6*v)-lam*s/2,
                gap if equal_resets else c-h*(gap*gap+gap*s)/v-lam*gap/s,
                netK-h*Q*Q*Q/(3*v)-h*Q*Q*s/(2*v)+h*gap*gap*s/(2*v)+h*gap*gap*gap/(3*v)
                    +q*c-lam*(Q*Q-gap*gap)/(2*s)]
    b=2*mu/v
    # Direct transcription of (78)-(80), without optimizer code, epigraphs or
    # its "W" substitution. All denominators are separated from zero on X.
    es=exponential(b*s); em=exponential(-b*s)
    ed=exponential(b*gap); eQ=exponential(b*Q)
    return [netL+h*(s*s*(1+es)/(2*mu*(1-es))+s/(b*mu))-lam*(s/(1-em)-1/b),
            gap if equal_resets else c+h*gap/mu+h*s*(1-ed)/(mu*(1-em))-lam*(ed-1)/(1-em),
            netK-h*q*s*es/(mu*(1-es))-h*(gap*gap-Q*Q)/(2*mu)-h*s*(eQ-ed)/(mu*b*(1-em))
                +c*q-lam*((eQ-ed)/(b*(1-em))-q/(1-em))]


def inverse(matrix):
    a=[row.copy()+[F(i==j) for j in range(3)] for i,row in enumerate(matrix)]
    for col in range(3):
        pivot=next((i for i in range(col,3) if a[i][col]),None)
        if pivot is None:
            raise ValueError("Singular section-7 witness Jacobian")
        a[col],a[pivot]=a[pivot],a[col]
        c=a[col][col]
        a[col]=[v/c for v in a[col]]
        for j in range(3):
            if col!=j:
                z=a[j][col]
                a[j]=[x-z*y for x,y in zip(a[j],a[col])]
    return [row[3:] for row in a]


def band_value(data,q,s,gap):
    Q=q+gap;S=Q+s
    v,mu,h,K,L,k,ell=(data[f] for f in ("sigma_squared","mu","h","K","L","k","ell"))
    if mu==0:
        den=2*S-s-q
        return h*(3*S*S-3*S*s+s*s-q*q)/(3*den)+v*(K/q+k+L/s+ell)/den
    b=2*mu/v
    C=exponential(-b*q)-1
    D=exponential(-b*Q)*(exponential(-b*s)-1)
    den=s*C-q*D
    return h*((S*S-Q*Q)*C-q*q*D)/(2*den)-h*v/(2*mu)+mu*((L+ell*s)*C+(K+k*q)*D)/den


def exact_zero_drift(data,witness):
    """Certify a rational joint parameter root exactly when the source data admit one."""
    q,s,gap,lam,eta,tau=(witness[k] for k in ("q","s","Delta","lambda","eta","tau"))
    M,u,d,v,h=(data[k] for k in ("M","u","d","sigma_squared","h"))
    Q=q+gap
    S=Q+s
    if not (0<q<=Q<S<=M and q<=u and s<=d and min(lam,eta,tau)>=0
            and data["K"]-eta*u>0 and data["L"]-tau*d>0
            and lam*(M-S)==0 and eta*(u-q)==0 and tau*(d-s)==0):
        return None
    cost_per_unit=data["k"]+data["ell"]+eta+tau
    residuals=[data["L"]-tau*d-h*s**3/(6*v)-lam*s/2,
               cost_per_unit-h*(gap**2+gap*s)/v-lam*gap/s,
               data["K"]-eta*u-h*Q**3/(3*v)-h*Q**2*s/(2*v)+h*gap**2*s/(2*v)+h*gap**3/(3*v)
                   +q*cost_per_unit-lam*(Q**2-gap**2)/(2*s)]
    if any(residuals):
        return None
    value,_=objective(0,v,h,data["K"],data["k"],data["L"],data["ell"],q,Q,S,capacity=M,up=u,down=d)
    return {"method":"section7_exact_rational_root","value":value,
            "band_and_multipliers":{k:str(x) for k,x in zip(("q","Q","S","lambda","eta","tau"),(q,Q,S,lam,eta,tau))},
            "row_residuals":[str(x) for x in residuals],"evidence":"All zero-drift parameter and complementarity equations hold in exact rational arithmetic."}


def enclose_optimum(primary, candidate_witness):
    d={k:rational(primary[k]) for k in ("mu","sigma_squared","h","K","k","L","ell","M","u","d")}
    scaled = abs(2*d['mu']*d['M']/d['sigma_squared'])
    tiny = max(0,len(str(scaled.denominator))-len(str(scaled.numerator))) if scaled else 0
    token=BITS.set(max(160,150+18*tiny))
    try:
        return _enclose(d,candidate_witness,tiny)
    finally:
        BITS.reset(token)


def _enclose(d,candidate_witness,tiny):
    w={k:rational(candidate_witness["section7."+k]) for k in ("q","s","Delta","eta","tau","lambda")}
    if d["mu"]==0:
        exact=exact_zero_drift(d,w)
        if exact is not None:
            return exact
    active=tuple(w[k]>0 for k in ("eta","tau","lambda"))
    center=[w[k] for k in (("eta" if active[0] else "q"),("tau" if active[1] else "s"),
                            ("lambda" if active[2] else "Delta"))]
    evaluated=system(d,active,center)
    jac=[[ (a.lo+a.hi)/2 for a in row.g] for row in evaluated]
    B=inverse(jac)
    fixed_point=[box(center[i])-sum(B[i][j]*evaluated[j].v for j in range(3)) for i in range(3)]
    for exponent in dict.fromkeys((max(10,4*tiny+12),max(10,3*tiny+8),10,8,6,4)):
        width=F(1,10**exponent)
        radii=[width*max(1,abs(x)) for x in center]
        X=[Interval(x-r,x+r) for x,r in zip(center,radii)]
        cells=system(d,active,X)
        jacX=[row.g for row in cells]
        K=[]
        for i in range(3):
            value=fixed_point[i]
            for j in range(3):
                factor=box(int(i==j))-sum(B[i][k]*jacX[k][j] for k in range(3))
                value+=factor*Interval(-radii[j],radii[j])
            K.append(rounded(value))
        # Brouwer: x -> x-BF(x) maps X into X, so F has a root because B
        # is invertible. Every such root is in the smaller Krawczyk image K.
        if not all(x.lo<y.lo<=y.hi<x.hi for x,y in zip(X,K)):
            continue
        q,s,delta,lam,eta,tau=coordinates(d,active,[Jet(v) for v in K])
        if d["k"]==d["ell"]==0 and not any(active[:2]):
            delta=jet(0)
        S=q+s+delta
        if (q.v.lo<=0 or s.v.lo<=0 or delta.v.lo<0 or min(lam.v.lo,eta.v.lo,tau.v.lo)<0
                or d["K"]-eta.v.hi*d["u"]<=0 or d["L"]-tau.v.hi*d["d"]<=0
                or not active[0] and q.v.hi>d["u"] or not active[1] and s.v.hi>d["d"]
                or not active[2] and S.v.hi>d["M"]):
            continue
        value=outward(band_value(d,q,s,delta).v,10**16)
        names=["eta" if active[0] else "q","tau" if active[1] else "s","lambda" if active[2] else "Delta"]
        def pair(x):
            return [str(x.lo),str(x.hi)]
        levels={"q":q.v,"Q":(q+delta).v,"S":S.v,"lambda":lam.v,"eta":eta.v,"tau":tau.v}
        return {"method":"section7_interval_fixed_point","active":{"up":active[0],"down":active[1],"capacity":active[2]},
                "root_coordinates":names,"center":[str(x) for x in center],"inclusion_domain":[pair(x) for x in X],
                "root_box":[pair(x) for x in K],"band_and_multiplier_intervals":{k:pair(v) for k,v in levels.items()},
                "value":value,
                "evidence":"Exact rational preconditioner and interval derivative inclusion; full feasible complementarity root. Section 7 identifies its unique nonnegative root with the optimal band."}
    return None

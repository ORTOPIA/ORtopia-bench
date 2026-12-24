"""Continuous diffusion (16)-(20), not the finite-population model.
Use a predictable multiplier under the same Brownian motion as the policy,
or compare to a signed linear-process resolvent.
"""
import numpy as np
from scipy.special import ndtr, gammaincc
import math
from solve import store

def fp(m,s):
    z=m/np.maximum(s,1e-40)
    return np.maximum(0.,m*ndtr(z)+s*np.exp(-z*z/2)/math.sqrt(2*math.pi))

def plain(a,x,mu,z,p):
    # v=e^-at, all exponents integral
    n=1200000
    v=np.linspace(0,1,n+1)
    m=sum(b*v**k for b,k in zip(x,p))
    s=np.sqrt(np.maximum(0.,sum(w*(1-v**(2*k)) for w,k in zip(z,p))))
    err=float(np.abs(x)@p/n)+1e-10
    return float(np.mean(fp(m[1:]-err,s[1:]))/a-1e-8),float(np.mean(fp(m[:-1]+err,s[:-1]))/a+1e-8)

def cond_bound(x,p,z):
    # Y=sum_i Y_i, independent uncontrolled OU components.
    # Fix time t, standardized Y_i(t) deviations Z_i iid standard normal.
    # For future u, put v=exp(-a*u). Conditional mean minus v^q Y(t)
    # is sum (v^p-v^q)Y_i(t). Bound its negative part using grouped
    # deterministic means and Cauchy on the centered deviations.
    # Divide by conditional sd sqrt(sum_i z_i(1-v^(2p_i))).
    # Cancel sqrt(1-v) first, then enclose geometric sums on cells.
    v=np.linspace(0.,1.,32769)
    den=sum(w*sum(v[:-1]**k for k in range(2*r)) for w,r in zip(z,p))
    fac=np.sqrt((1-v[:-1])/den)
    rows=[]
    for q in range(min(p),max(p)+1):
        negmean=0.
        variance=0.
        for r in sorted(set(p)):
            diff=sum(v[1:]**k for k in range(min(r,q),max(r,q)))
            b=x[p==r].sum()
            negmean=negmean+max(0.,-b*np.sign(q-r))*diff
            variance=variance+z[p==r].sum()*diff**2
        rows.append((fac*negmean,fac*np.sqrt(variance),q))
    return rows

def centered(a,x,mu,ga,c,z,p):
    # w_i=X_i-U_i, sum w_i=S^+, S=Y+sum k_i exp(-mu_i.)*w_i.
    # For any nonnegative adapted lambda:
    # C >= E int exp(-at) lambda_t Y_t + sum_i E int exp(-at) w_i(t)
    # [ c_i - lambda_t + k_i int exp(-(a+mu_i)u) Et lambda(t+u) du ].
    # Set lambda=0 for Y<=0, m for Y>0 outside a Gaussian ball, D
    # for Y>0 inside. For k_i<0 use lambda<=cap, k_i>0 use lambda>=m
    # on positive Y and a conditional crossing probability bound.
    k=mu-ga
    m=float(min(c))
    cap=float(min((c/(1+np.maximum(-k,0)/(a+mu)))[k<=0]))
    assert cap>=m and np.any(k==0)
    L,U=plain(a,x,mu,z,p)
    upper=float(min(c[k==0]))*U   # all waiting on neutral class
    nf=len(p)
    rows=cond_bound(x,p,z)
    candidates=[]
    for radius in np.arange(3.,6.001,.025):
        ratio,q=min((float(max(r+s*radius))+1e-9,q) for r,s,q in rows)
        prob=max(0.,float(ndtr(-ratio))-1e-10)
        D=max(m,min(cap,float(min(c[k>0]+k[k>0]*m*prob/(a+mu[k>0]))))-1e-10)
        # E[Z_1^+; norm(Z)>R]=P(chi_{n+1}>R)/sqrt(2*pi).
        loss=gammaincc(.5*nf,.5*radius**2)*sum(np.maximum(x,0)/(a+mu))
        loss+=math.sqrt(sum(z)/(2*math.pi))*gammaincc(.5*(nf+1),.5*radius**2)/a
        lower=D*L-(D-m)*loss
        candidates.append((lower,radius,q,D,ratio,prob,loss))
    best=max(candidates)
    store('gaussian_dual.json',dict(radius=float(best[1]),power=int(best[2]),D=best[3],
        ratio=best[4],crossing=best[5],tail=float(best[6]),base=m,OU=[L,U],
        neutral=int(np.flatnonzero((k==0)&(c==min(c[k==0])))[0])))
    return float(best[0]),float(upper),'adapted conditional-Gaussian dual; neutral class feedback'

def filtered_negative(a,x,mu,z,theta,j,ga):
    # H=Y-b exp(-g.)*Y. K_i=exp(-mu_i t)-b(exp(-g.)*exp(-mu_i .))(t).
    # Its mean is const*(1-b/g+b/g exp(-g t))+sum(x_i+theta)K_i.
    # Its variance is sum sigma_i^2 int_0^t K_i(u)^2 du, monotone.
    n=360000
    g=ga[j]
    b=g-mu[j]
    v=np.linspace(0.,1.,n+1)
    t=-np.log(np.maximum(1.e-100,v))/a
    def J(r):return -np.expm1(-r*t)/r
    m=-len(x)*theta*(1-b/g+b/g*np.exp(-g*t))
    lip=len(x)*abs(theta)*b/a
    var=np.zeros_like(t)
    for r,w,xi in zip(mu,z,x):
        if r==g:
            # |d(t*v^p)/dv| <= (1+p/(e*(p-1)))/a on [0,1]
            assert g/a>1
            K=np.exp(-g*t)*(1-b*t)
            D=g/a+b/a*(1+g/(math.e*(g-a)))
            h=2*g
            E=np.exp(-h*t)
            q1=(J(h)-t*E)/h
            q2=(2*q1-t*t*E)/h
            I=J(h)-2*b*q1+b*b*q2
        else:
            A=1-b/(g-r)
            B=b/(g-r)
            K=A*np.exp(-r*t)+B*np.exp(-g*t)
            D=(abs(A)*r+abs(B)*g)/a
            I=A*A*J(2*r)+2*A*B*J(r+g)+B*B*J(2*g)
        var+=2*r*w*I
        m+=(xi+theta)*K
        lip+=abs(xi+theta)*D
    err=lip/n+1.e-9
    # Truncating v=0 to 1e-100 for evaluation alters endpoint far less
    # than the outward allowance (smallest power >=3).
    lo=fp(-m[1:]-err,np.sqrt(np.maximum(0.,var[1:]-1e-10)))
    hi=fp(-m[:-1]+err,np.sqrt(np.maximum(0.,var[:-1]+1e-10)))
    return float(np.mean(lo)/a)-1e-9,float(np.mean(hi)/a)+1e-9

def noncentered(a,x,mu,ga,c,z,theta):
    # Let B_i=1-k_i/(a+mu_i); D_i discounted occupation of waiting.
    # sum B_i D_i = E int exp(-at)(Y+S^-). Choose j minimizing c_i/B_i.
    # b=-k_j>0, g=gamma_j. Resolve linear feedback exactly:
    # S=H-b exp(-g.)*S^- + sum_{i!=j} R_i*w_i
    # R_i=b exp(-g.)+k_i K_i. For k_i>=0, K_i<=exp(-mu_i.).
    # For k_i<0 use K_i>=-b exp(-g.)*exp(-mu_i.).
    k=mu-ga
    B=(a+ga)/(a+mu)
    j=int(np.argmin(c/B))
    lam=c[j]/B[j]
    g=ga[j]
    b=g-mu[j]
    assert b>0
    Y=-len(x)*theta/a+sum((x+theta)/(a+mu))
    L,U=filtered_negative(a,x,mu,z,theta,j,ga)
    # A fraction of H^- can be kept in the lower bound:
    # S^- >= H^- - sum_{i!=j} R_i^+*w_i. Pay the convolution loss
    # from the nonnegative slack c_i-lambda B_i. For fixed j,
    # S^- <= H^-+b exp(-g.)*S^-.
    mass=b/(a+g)+np.maximum(0,k)/(a+mu)+b*np.maximum(0,-k)/((a+g)*(a+mu))
    frac=max(0.,min(1.,min((c[i]/lam-B[i])/mass[i] for i in range(len(c)) if i!=j))-1e-9)
    lower=lam*(Y+frac*max(0.,L))
    upper=lam*(Y+U/(1-b/(a+g)))
    store('filtered_gaussian.json',dict(index=j,lambda_cost=float(lam),free_mean=float(Y),
           neg_interval=[L,U],fraction=float(frac),feedback=float(b/(a+g))))
    return float(lower),float(upper),'linear Gaussian resolvent; negative-part comparison using action slacks'

def refine(d,tier,fn,end):
    d=d['base_instance']['parameters']
    a,theta=d['alpha'],d['theta']
    x,mu,ga,h,pay=[np.asarray(d[y],float) for y in ('x','mu','gamma','h','p')]
    c=h+ga*pay
    z=np.asarray(d['derived']['z'])
    assert np.allclose(2*mu*z,d['derived']['sigma_squared']) and np.allclose(c,d['derived']['c'])
    p=np.rint(mu/a).astype(int)
    assert np.all(p*a==mu) and min(p)>=3 and max(p)<=8
    if theta==0:
        lo,hi,method=centered(a,x,mu,ga,c,z,p)
    else:
        lo,hi,method=noncentered(a,x,mu,ga,c,z,theta)
    assert 0<=lo<=hi
    return dict(lower_bound=lo-1e-7,upper_bound=hi+1e-7,method=method,scope='original discounted diffusion (16)-(20)')


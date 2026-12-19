"""Solve the joint Brownian control problem from the ten primary inputs."""
from fractions import Fraction
from itertools import product
import math
from time import perf_counter

from mpmath import mp
from scipy.optimize import minimize

from .brownian_band_certificate import objective, outward, rational
from .brownian_section7_certificate import enclose_optimum


KEYS = ('mu', 'sigma_squared', 'K', 'k', 'L', 'ell', 'h', 'M', 'u', 'd')


def inputs(data):
    def numeric(value):
        if isinstance(value, (bool, str)):
            raise ValueError('Primary and derived inputs must be JSON numbers')
        return rational(value)
    p = {k: numeric(data[k]) for k in KEYS}
    if min(p[k] for k in ('sigma_squared','K','L','h','M','u','d')) <= 0 or min(p['k'],p['ell']) < 0:
        raise ValueError('Positive variance, caps, fixed costs and holding rate, and nonnegative unit costs required')
    extra = data.get('derived', {})
    if not isinstance(extra,dict):
        raise ValueError('derived must be an object')
    beta = 2*p['mu']/p['sigma_squared']
    if 'beta' in extra and abs(numeric(extra['beta'])-beta) > 2*Fraction(math.ulp(float(beta))):
        raise ValueError('Supplied beta disagrees with the Brownian parameters')
    if not p['mu'] and 'sigma_2' in extra and numeric(extra['sigma_2']) != p['sigma_squared']:
        raise ValueError('Supplied zero-drift variance differs from sigma_squared')
    return p


def mpnum(x):
    return mp.mpf(x.numerator)/x.denominator


def initial_band(p):
    """Minimize (39) numerically for a starting point; no proof uses this objective evaluation."""
    M, u, d, v, h, mu = [mpnum(p[k]) for k in ('M','u','d','sigma_squared','h','mu')]
    K,k,L,ell = [mpnum(p[k]) for k in ('K','k','L','ell')]
    upper_q, upper_s = float(min(1,u/M)), float(min(1,d/M))
    x0 = [min(.23,upper_q/2), min(.26,upper_s/2), .18]
    def approximate(x):
        q, s, gap = (mp.mpf(float(a))*M for a in x)
        Q, S = q+gap, q+gap+s
        if q <= 0 or s <= 0:
            return 1e80
        if mu == 0:
            return float((h*(3*S*S-3*S*s+s*s-q*q)/3+v*(K/q+k+L/s+ell))/(2*S-s-q))
        beta = 2*mu/v
        C = mp.expm1(-beta*q)
        D = mp.exp(-beta*Q)*mp.expm1(-beta*s)
        den = s*C-q*D
        return float(h*(((S*S-Q*Q)*C-q*q*D)/(2*den)-v/(2*mu))
                     + mu*((L+ell*s)*C+(K+k*q)*D)/den)
    scale = max(1, abs(approximate(x0)))
    result = minimize(lambda x: approximate(x)/scale, x0, method='SLSQP',
                      bounds=[(upper_q*1e-12,upper_q),(upper_s*1e-12,upper_s),(0,1)],
                      constraints=[{'type':'ineq','fun':lambda x: 1-sum(x)}],
                      options={'ftol':1e-13,'maxiter':120})
    return [mp.mpf(float(t))*M for t in result.x]


def solve(data):
    started = perf_counter()
    p = inputs(data)
    # Near zero drift, the residuals contain removable cancellations up to order three.
    bscale = abs(2*p['mu']*p['M']/p['sigma_squared'])
    digits = 70 if not bscale else max(70, 45+3*max(0, len(str(bscale.denominator))-len(str(bscale.numerator))))
    with mp.workdps(digits):
        h, v, mu, K, L, k, ell, M, u, d = (mpnum(p[a]) for a in
                                            ('h','sigma_squared','mu','K','L','k','ell','M','u','d'))
        guess = initial_band(p)
        gq, gs, gap = guess
        preferred = (abs(gq-u)<mp.mpf('1e-5')*u, abs(gs-d)<mp.mpf('1e-5')*d,
                     abs(gq+gs+gap-M)<mp.mpf('1e-5')*M)
        masks = sorted(product((False,True),repeat=3),key=lambda m:sum(i!=j for i,j in zip(m,preferred)))
        beta = 2*mu/v
        for count, mask in enumerate(masks,1):
            up, down, cap = mask
            def coordinates(x,y,z):
                q,eta = (u,x) if up else (x,0)
                s,tau = (d,y) if down else (y,0)
                delta,lam = (M-q-s,z) if cap else (z,0)
                return q,s,delta,lam,eta,tau
            def equations(x,y,z):
                q,s,delta,lam,eta,tau = coordinates(x,y,z)
                Q = q+delta
                c = k+eta+ell+tau
                if not mu:
                    return (L-tau*d-h*s**3/(6*v)-lam*s/2,
                            c-h*delta*(delta+s)/v-lam*delta/s,
                            K-eta*u-h*(Q**3-delta**3)/(3*v)
                                -(h*s/v+lam/s)*(Q**2-delta**2)/2+q*c)
                denominator = -mp.expm1(-beta*s)
                pos = -mp.expm1(beta*s)
                return (L-tau*d+h*(s*s*(1+mp.exp(beta*s))/(2*mu*pos)+s/(beta*mu))
                            -lam*(s/denominator-1/beta),
                        c+h*delta/mu-(lam+h*s/mu)*mp.expm1(beta*delta)/denominator,
                        K-eta*u-h*q*s*mp.exp(beta*s)/(mu*pos)-h*(delta**2-Q**2)/(2*mu)
                            -(lam+h*s/mu)*mp.exp(beta*delta)*mp.expm1(beta*q)/(beta*denominator)
                            +q*(c+lam/denominator))
            unit = max(mp.mpf('.01'),k+ell,h*M/4)
            initial = (unit/3 if up else gq, unit/3 if down else gs, unit/3 if cap else gap)
            try:
                root = mp.findroot(equations,initial,tol=mp.mpf('1e-47'),maxsteps=35)
                q,s,delta,lam,eta,tau = coordinates(*root)
                if q<=0 or s<=0 or min(delta,lam,eta,tau)<-mp.mpf('1e-30'):
                    continue
                # The proof checks feasibility and interval inclusion afresh on exact decimals.
                if k+ell==0 and not up and not down:
                    delta = mp.mpf(0)
                witness = {'section7.'+name: mp.nstr(value,digits-14) for name,value in
                           zip(('q','s','Delta','lambda','eta','tau'),(q,s,delta,lam,eta,tau))}
                certificate = enclose_optimum(p,witness)
            except (ArithmeticError,ValueError):
                continue
            if certificate is None:
                continue
            opt = certificate.pop('value')
            certificate['optimum_interval'] = [str(opt.lo),str(opt.hi)]
            # Use only terminating rationals and enforce every limit exactly,
            # even when binary64 would round an active limit to its other side.
            q, s, delta = [Fraction(mp.nstr(x,32)) for x in (q,s,delta)]
            q = min(q,p['u'],p['M'])
            S = min(p['M'],q+delta+s)
            Q = max(q,q+delta,S-p['d'])
            value,bits = objective(*(p[n] for n in ('mu','sigma_squared','h','K','k','L','ell')),
                                   q,Q,S,capacity=p['M'],up=p['u'],down=p['d'],tolerance='1e-23')
            value = outward(value,10**22)
            upper = min(value.hi,opt.hi)
            if upper < opt.lo:
                raise ArithmeticError('Disjoint optimum and feasible-policy bounds')
            return {'reference_policy':dict(q=str(q),Q=str(Q),S=str(S)),
                    'reference_cost_interval':[str(value.lo),str(value.hi)],
                    'original_optimum_certificate':certificate,
                    'original_lower_bound':str(opt.lo),'original_upper_bound':str(upper),
                    'optimal_policy_gap_upper':str(value.hi-opt.lo),
                    'global_optimum_proved': value.lo==value.hi==opt.lo,
                    'objective_value':float((value.lo+value.hi)/2),
                    'candidate_active_sets_tried':count,'objective_enclosure_bits':bits,
                    'runtime_seconds':perf_counter()-started}
    raise ArithmeticError('No active set produced a certified Section 7 root for these inputs')

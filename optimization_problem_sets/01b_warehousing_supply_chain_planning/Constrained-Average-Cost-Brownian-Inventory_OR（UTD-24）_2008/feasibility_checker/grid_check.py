"""Independently enclose (39) for every grid band and verify each grid and continuous solution."""
import argparse
from decimal import Decimal
from fractions import Fraction as F
import hashlib
import importlib.util
import json
import math
from pathlib import Path
from time import perf_counter

import numpy as np
from mpmath import iv,mp

import continuous_check as original


def brackets(obj):
    if isinstance(obj,I):
        return obj
    if isinstance(obj,F):
        x=float(obj)
        return I(np.nextafter(x,-np.inf),np.nextafter(x,np.inf))
    return I(obj,obj)


class I:
    """Binary64 intervals with directed outward rounding after every operation."""
    def __init__(self,lo,hi):
        self.lo,self.hi=lo,hi

    @staticmethod
    def out(lo,hi):
        return I(np.nextafter(lo,-np.inf),np.nextafter(hi,np.inf))

    def __add__(self,y):
        y=brackets(y)
        return I.out(self.lo+y.lo,self.hi+y.hi)

    __radd__=__add__

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __sub__(self,y):
        return self+-brackets(y)

    def __rsub__(self,y):
        return brackets(y)+-self

    def __mul__(self,y):
        y=brackets(y)
        a,b,c,d=self.lo*y.lo,self.lo*y.hi,self.hi*y.lo,self.hi*y.hi
        return I.out(np.minimum(np.minimum(a,b),np.minimum(c,d)),np.maximum(np.maximum(a,b),np.maximum(c,d)))

    __rmul__=__mul__

    def __truediv__(self,y):
        y=brackets(y)
        if np.any((y.lo<=0)&(y.hi>=0)):
            raise ArithmeticError('Interval division through zero')
        return self*I.out(1./y.hi,1./y.lo)

    def __rtruediv__(self,y):
        return brackets(y)/self


def exp(x):
    # Taylor polynomial on [-1/2,1/2] plus a rational remainder, followed by
    # exact range restoration by squaring. Does not assume an ulp bound on libm.exp.
    scale=0
    magnitude=max(float(np.max(np.abs(x.lo))),float(np.max(np.abs(x.hi))))
    while magnitude>0.45:
        magnitude/=2
        scale+=1
    y=x/(2**scale)
    result=brackets(1.)
    degree=17
    for j in range(degree,0,-1):
        result=1+(y/j)*result
    tail=brackets(F(2,2**(degree+1)*math.factorial(degree+1))).hi
    result=result+I(-tail,tail)
    for _ in range(scale):
        result=result*result
    return result


def grid_cost(p,q,s,gap):
    v,mu,h,K,k,L,ell=(p[a] for a in ('sigma_squared','mu','h','K','k','L','ell'))
    Q=q+gap
    S=Q+s
    if mu.lo<=0<=mu.hi:
        return (h*(3*S*S-3*S*s+s*s-q*q)/3+v*(K/q+k+L/s+ell))/(2*S-s-q)
    b=2*mu/v
    C=exp(-b*q)-1
    D=exp(-b*Q)*(exp(-b*s)-1)
    den=s*C-q*D
    return h*(((S*S-Q*Q)*C-q*q*D)/(2*den)-v/(2*mu))+mu*((L+ell*s)*C+(K+k*q)*D)/den


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decode(path):
    return json.loads(path.read_text(encoding='utf-8-sig'),parse_float=Decimal)


def verify_grid(path,answer):
    started=perf_counter()
    data=decode(path)
    digest=sha(path)
    if answer['instance_sha256']!=digest:
        raise ValueError('Input fingerprint mismatch')
    n=data['grid']['levels']
    M,u,d=(F(data[a]) for a in ('M','u','d'))
    ii,jj,kk=(answer['selected_index'][v] for v in ('i','j','k'))
    q0,s0=u*ii/n,d*jj/n
    Q0=q0+(M-q0-s0)*kk/(n-1)
    S0=Q0+s0
    if not (1<=ii<=n and 1<=jj<=n and 0<=kk<n and 0<q0<=Q0<S0<=M and s0<=d and q0<=u
            and [q0,Q0,S0]==[F(answer['original_feasible_policy'][v]) for v in ('q','Q','S')]):
        raise ValueError('Incorrect selected grid band')
    mp.dps=iv.dps=85
    enclosed,exact=original.cost_from_ode(data,(q0,Q0,S0))
    lo,hi=map(F,answer['original_policy_cost_interval'])
    if not ((lo<=exact<=hi) if exact is not None else original.interval(lo)<=enclosed<=original.interval(hi)):
        raise ValueError('Independent boundary ODE disagrees on the selected policy cost')
    p={k:brackets(F(data[k])) for k in ('M','u','d','h','K','k','L','ell','mu','sigma_squared')}
    limit=np.nextafter(float(hi),np.inf)
    lower_other=math.inf
    checked=ambiguous=ties=0
    for i in range(1,n+1):
        q=u*i/n
        # Determine admissible pairs independently using exact primitive decimals.
        pairs=[(j,k) for j in range(1,n+1) if q+d*j/n<=M
               for k in range(n if q+d*j/n<M else 1)]
        if not pairs:
            continue
        j,k=np.asarray(pairs,dtype=np.int64).T
        s=p['d']*brackets(j)/n
        g=(p['M']-brackets(q)-s)*brackets(k)/(n-1)
        bounds=grid_cost(p,brackets(q),s,g)
        if not np.all(np.isfinite(bounds.lo)) or np.any(bounds.lo>bounds.hi):
            raise ArithmeticError('Unusable grid objective enclosure')
        others=~((i==ii)&(j==jj)&(k==kk))
        certain=others&(bounds.lo>limit)
        if np.any(certain):
            lower_other=min(lower_other,float(bounds.lo[certain].min()))
        for j1,k1 in zip(j[others&~certain],k[others&~certain]):
            ambiguous+=1
            sj=d*int(j1)/n
            Q=q+(M-q-sj)*int(k1)/(n-1)
            other,other_exact=original.cost_from_ode(data,(q,Q,Q+sj))
            if exact is not None and other_exact==exact:
                ties+=1
                lower_other=min(lower_other,np.nextafter(float(exact),-np.inf))
            elif other.a>original.interval(hi).b:
                lower_other=min(lower_other,np.nextafter(float(other.a),-np.inf))
            else:
                raise ValueError(f'Grid optimality unresolved for distinct competitor {(i,j1,k1)}')
        checked+=len(pairs)
    if checked!=data['grid']['distinct_feasible_policies'] or min(2*checked,checked+1)<=data['grid']['strict_size_threshold']:
        raise ValueError('Grid count or threshold mismatch')
    ng=answer.get('gurobi',{})
    if ng and (ng['variable_count']!=2*checked or ng['row_count']!=checked+1 or ng['nonzeros']!=4*checked
               or ng['status']!=2 or abs(float(ng['objective'])-float(hi))>1e-7):
        raise ValueError('Native grid model dimensions, solution status or objective disagree')
    return dict(separately_scanned_bands=checked, optimum_interval=[str(lo),str(hi)],
                additional_exact_ties=ties, independent_seconds=perf_counter()-started)

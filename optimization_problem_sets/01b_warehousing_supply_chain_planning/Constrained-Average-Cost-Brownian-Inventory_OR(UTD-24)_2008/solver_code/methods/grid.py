"""Enumerate feasible rational bands in blocks and compute their regenerative LP rows."""
from decimal import Decimal
from fractions import Fraction as F
import json
from pathlib import Path

import numpy as np


def read(path):
    data=json.loads(Path(path).read_text(encoding='utf-8-sig'),parse_float=Decimal)
    p={k:F(data[k]) for k in ('mu','sigma_squared','h','K','k','L','ell','M','u','d')}
    if min(p[k] for k in ('sigma_squared','h','K','L','M','u','d'))<=0 or min(p['k'],p['ell'])<0:
        raise ValueError('Invalid physical parameters')
    n=data['grid']['levels']
    if not isinstance(n,int) or isinstance(n,bool) or n<2:
        raise ValueError('Grid levels must be an integer >=2')
    return data,p,n


def blocks(p,n):
    """Stream one lower replenishment level at a time. All feasibility tests use rationals."""
    M,u,d=(p[k] for k in ('M','u','d'))
    js=np.arange(1,n+1,dtype=np.int32)
    kaxis=np.arange(n,dtype=np.int32)
    for i in range(1,n+1):
        q=u*i/n
        remaining=(M-q)*n/d
        jmax=min(n,remaining.__floor__())
        if jmax<1:
            continue
        j=np.repeat(js[:jmax],n)
        k=np.tile(kaxis,jmax)
        if remaining==jmax:
            j,k=j[:-(n-1)],k[:-(n-1)]
        yield i,q,j,k


def coordinates(p,n,i,j,k):
    q,s=p['u']*int(i)/n,p['d']*int(j)/n
    gap=(p['M']-q-s)*int(k)/(n-1)
    return q,q+gap,q+gap+s


def coefficients(p,n,q,j,k):
    """First exit from (0,S): upper/lower transition probability, duration and cost integral."""
    M,v,mu,h,K,kcost,L,ell,d=[float(p[a]) for a in ('M','sigma_squared','mu','h','K','k','L','ell','d')]
    q=float(q)
    s=d*j/n
    Q=q+(M-q-s)*k/(n-1)
    S=Q+s
    if not mu:
        up=q/S
        down=s/S
        t0=q*(S-q)/v
        tS=Q*s/v
        h0=q*(S*S-q*q)/(3*v)
        hS=Q*s*(S+Q)/(3*v)
    else:
        beta=2*mu/v
        denominator=-np.expm1(-beta*S)
        up=-np.expm1(-beta*q)/denominator
        down=np.exp(-beta*Q)*(-np.expm1(-beta*s))/denominator
        t0=(S*up-q)/mu
        tS=(s-S*down)/mu
        h0=(S*S*up-q*q-v*t0)/(2*mu)
        hS=(s*(S+Q)-S*S*down-v*tS)/(2*mu)
    c0=K+kcost*q+h*h0
    cS=L+ell*s+h*hS
    if not all(np.all(np.isfinite(a)) and np.all(a>0) for a in (up,down,t0,tS,c0,cS)):
        raise ArithmeticError('The exit probabilities, holding integral or cycle lengths are numerically invalid')
    return up,down,t0,tS,c0,cS

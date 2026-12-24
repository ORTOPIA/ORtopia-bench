"""Private-free, heterogeneous cross-product price, demand, processing and lead-time primitives."""
from fractions import Fraction as F
from pathlib import Path
import json
import numpy as np
from core import sha
from stockprice_run import npz

PARENT='d88e000dd4633db4bd07e6656c2e24e0c9937992a90d784d8d2bdc2255a4a75d'
METHOD='heterogeneous_multiclass_reflected_workload_HJB'
TICK=1<<22
MULT=1<<22
KEYS=('intercept','linear','curvature','service','lead','variability','ring','cross','next','expedite_ratio')



def arrays(folder):
    with np.load(folder/'data.npz',allow_pickle=False) as z:return {k:z[k].astype('i8') for k in KEYS}


class Market:
    def __init__(self,d,h):
        self.d=d;self.h=h;self.to=h['next'];self.back=np.argsort(self.to)
        self.r=h['ring'];self.cr=h['cross'];self.prev_r=np.roll(self.r,1);self.prev_c=self.cr[self.back]
        self.a,self.b,self.c,self.s=(h[k] for k in ('intercept','linear','curvature','service'))
    def off(self,v):
        return self.r*np.roll(v,-1)+self.prev_r*np.roll(v,1)+self.cr*v[self.to]+self.prev_c*v[self.back]
    def q(self,mu,initial=None,steps=14):
        a=self.a-mu*self.s;b=self.b;c=self.c
        v=np.full(len(a),0.8) if initial is None else initial.copy()
        for _ in range(steps):
            rhs=a-2*self.off(v);v=rhs/(b+np.sqrt(b*b+3*c*rhs))
        return v
    def inverse(self,v,steps=16):
        diag=self.b+3*self.c*v;z=self.s/diag
        for _ in range(steps):z=(self.s-self.off(z))/diag
        return z
    def solve(self):
        h=self.q(0);zz=self.inverse(h);q=h;u=0;D=self.d['service_denominator']
        for _ in range(4):
            z=self.inverse(q,7);u+=2*(np.sum(self.s*q)-D)/np.sum(self.s*z);q=self.q(u,q,9)
        mid=round(u*MULT);side=48
        qm=self.q((mid-side)/MULT,q,12);qp=self.q((mid+side)/MULT,q,12)
        def tick(v):return np.rint(v*TICK).astype('<i4')
        return dict(hat=tick(h),bar=tick(q),left=tick(qm),right=tick(qp),direction=tick(zz),capacity_dual=np.array([mid-side,mid,mid+side],'<i4'))

"""Certified full-state finite-horizon booking control, for the frozen H002 cases."""
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import signal
import socket
import sys
import time
import numpy as np

from core import save,sha
import policy_flow

PIDS=('P0450',)




def frac(x):
    return Fraction.from_float(float(x))


def dyadic(arr):
    a=np.asarray(arr,dtype=object);pairs=[Fraction(x) for x in a.ravel()]
    den=max(x.denominator for x in pairs)
    if den&(den-1):raise ValueError('Expected exact binary64 dyadics')
    return np.array([x.numerator*(den//x.denominator) for x in pairs],dtype=object).reshape(a.shape),den


def ceildiv(a,b):
    return -((-a)//b)


class Arithmetic:
    """Prepare integer numerators for frozen primitives or literal LP coefficients."""
    def __init__(self,d,a,native):
        self.T=d['periods'];self.choice=d['arrival_model']=='choice';self.native=native
        states,owner,item,child,depth=policy_flow.graph(a)
        self.S=len(states);self.n=len(a['fare']);self.depth=depth
        if self.n>31:raise ValueError('Policy bit mask overflow')
        self.eligible=np.zeros((self.S,self.n),bool);self.eligible[owner,item]=True
        self.child=np.zeros((self.S,self.n),dtype='int32');self.child[owner,item]=child
        self.bits=1<<np.arange(self.n,dtype='uint32')
        self.rows=np.arange(self.S)
        self.Hcash=math.ceil(float(np.max(a['fare'])))+1
        fare=np.array([frac(x) for x in a['fare']],dtype=object)
        pp=np.full((1,self.n),d['arrival']) if self.choice else a['arrival']
        P=np.array([frac(x) for x in pp.ravel()],dtype=object).reshape(pp.shape)
        C=np.array([frac(x) for x in (pp*a['fare']).ravel()],dtype=object).reshape(pp.shape) if native else P*fare
        pc=1-frac(1.-d['arrival']) if native and self.choice else P[0,0]
        p1,dp=dyadic(P);c1,dc=dyadic(C);self.D=max(dp,dc,pc.denominator)
        self.P=p1*(self.D//dp);self.C=c1*(self.D//dc);self.pc=int(pc*self.D)
        if self.choice:
            weights=[1.]+list(a['attraction']/d['outside']) if native else [d['outside'],*a['attraction']]
            v,_=dyadic([frac(x) for x in weights]);self.out=int(v[0]);self.w=v[1:]
            self.mass_factor=max(Fraction(1),1+Fraction(int(self.P[0,0])-self.pc,self.D))
            self.conserves_mass=int(self.P[0,0])==self.pc
        else:
            if any(sum(row)>self.D for row in self.P):raise ValueError('Invalid arrival probabilities')
            self.mass_factor=Fraction(1)
            self.conserves_mass=True
        self.initial_upper=self.Hcash*self.T*self.mass_factor**self.T

    def gain(self,t,S,v0,v1):
        i=0 if self.choice else t
        price=self.pc if self.choice else self.P[i]
        return self.C[i]*S+self.P[i]*v1[self.child]-price*v0[:,None]

    def select(self,g):
        if not self.choice:return self.eligible&(g>0)
        # Subset maximization: include j iff its gain exceeds the current
        # weighted ratio. Processing exact descending gains yields an optimum.
        order=np.argsort(-g,axis=1,kind='stable');den=np.full(self.S,self.out,dtype=object);num=np.zeros(self.S,dtype=object)
        mask=np.zeros_like(self.eligible)
        for j in order.T:
            q=g[self.rows,j];w=self.w[j];yes=self.eligible[self.rows,j]&(q*den>num)
            mask[self.rows,j]=yes;num+=np.where(yes,q*w,0);den+=np.where(yes,w,0)
        return mask

    def increment(self,g,m,up):
        if self.choice:
            w=m*self.w;num=(w*g).sum(axis=1);den=self.D*(self.out+w.sum(axis=1))
        else:num=(m*g).sum(axis=1);den=self.D
        return ceildiv(num,den) if up else num//den

    def unclear(self,lo,hi,m,active):
        if self.choice:
            w=m*self.w;den=self.out+w.sum(axis=1)
            # Remove each product's own included contribution on both sides.
            # This does not require subtracting a rounded interval quantity.
            lower=(lo*(den[:,None]-w))-((w*hi).sum(axis=1)[:,None]-w*hi)
            upper=(hi*(den[:,None]-w))-((w*lo).sum(axis=1)[:,None]-w*lo)
        else:lower,upper=lo,hi
        return int(np.count_nonzero(active[:,None]&self.eligible&((m&(lower<0))|(~m&(upper>0)))))


def backward(c,precision,policy=None):
    if not 8<=precision<=50000:raise ValueError('Invalid precision')
    S=1<<precision;lo=np.zeros(c.S,dtype=object);hi=lo.copy()
    if policy is not None and (policy.shape!=(c.T,c.S) or policy.dtype!=np.uint32 or np.any(policy>=2**c.n)):raise ValueError('Invalid saved policy')
    output=np.empty((c.T,c.S),dtype='uint32');unknown=0;checked=0
    for t in reversed(range(c.T)):
        active=c.depth<=t;checked+=int(c.eligible[active].sum())
        gl=c.gain(t,S,lo,lo);gh=c.gain(t,S,hi,hi)
        mask=c.select(gl+gh) if policy is None else (policy[t,:,None]&c.bits)!=0
        if np.any(mask&~c.eligible):raise ValueError('Policy sells unavailable inventory')
        output[t]=(mask*c.bits).sum(axis=1,dtype='uint32')
        local=c.unclear(c.gain(t,S,hi,lo),c.gain(t,S,lo,hi),mask,active)
        unknown+=local
        # If all reachable signs are certified, mask also maximizes at the
        # upper endpoint on every relevant state. Otherwise explicitly maximize
        # the upper Bellman recurrence to retain a rigorous global upper bound.
        best_hi=c.select(gh) if local else mask
        lo=lo+c.increment(gl,mask,False);hi=hi+c.increment(gh,best_hi,True)
        if np.any(lo[active]>hi[active]):raise ArithmeticError('Inverted Bellman interval')
    return output,dict(reachable_action_signs=checked,ambiguous_signs=unknown,backward_lower=int(lo[-1]),backward_upper=int(hi[-1]))


def forward(c,precision,policy):
    """Propagate probability intervals by a separate occupation-flow recurrence."""
    scale=1<<precision;lower=np.zeros(c.S,dtype=object);lower[-1]=scale;upper=lower.copy();Rlo=0;Rhi=0
    for t in range(c.T):
        masks=(policy[t,:,None]&c.bits)!=0
        if np.any(masks&~c.eligible):raise ValueError('Inadmissible forward transition')
        i=0 if c.choice else t
        if c.choice:
            weight=masks*c.w;ws=weight.sum(axis=1);den=c.D*(c.out+ws)
            stay=c.D*c.out+(c.D-c.pc)*ws
            sale=weight*c.P[i];reward=(weight*c.C[i]).sum(axis=1)
        else:
            den=np.full(c.S,c.D,dtype=object);sale=masks*c.P[i];stay=den-sale.sum(axis=1);reward=(masks*c.C[i]).sum(axis=1)
        if np.any(stay<0):raise ArithmeticError('Negative retained occupation')
        Rlo+=sum(lower*reward//den);Rhi+=sum(ceildiv(upper*reward,den))
        low_next=lower*stay//den;up_next=ceildiv(upper*stay,den)
        for j in range(c.n):
            a=np.flatnonzero(masks[:,j]&(upper>0))
            np.add.at(low_next,c.child[a,j],lower[a]*sale[a,j]//den[a])
            np.add.at(up_next,c.child[a,j],ceildiv(upper[a]*sale[a,j],den[a]))
        lower,upper=low_next,up_next
        if c.conserves_mass and (sum(lower)>scale or sum(upper)<scale):raise ArithmeticError('Forward probability closure failed')
    return int(Rlo),int(Rhi)


def pair(f):
    return [str(f.numerator),str(f.denominator)]


def outward(x,up):
    val=float(x)
    if (up and frac(val)<x) or (not up and frac(val)>x):
        val=float(np.nextafter(val,np.inf if up else -np.inf))
    return val


def certify(c,precision,policy):
    if precision==0:
        if np.any(policy):raise ValueError('Invalid baseline policy')
        low=Fraction(0);high=c.initial_upper
        return dict(proved=False,precision=0,reachable_action_signs=0,ambiguous_signs=None,
                    policy_lower=pair(low),policy_upper=pair(low),global_lower=pair(low),global_upper=pair(high))
    _,b=backward(c,precision,policy);lo,hi=forward(c,precision,policy);S=1<<precision
    lower=max(lo,b['backward_lower']);upper=b['backward_upper'];proved=b['ambiguous_signs']==0
    if lo>hi or lower>hi or lower>upper:raise ArithmeticError('Independent occupation replay disagrees')
    if proved:
        upper=min(upper,hi)
        if lower>upper:raise ArithmeticError('Proved policy value is outside the Bellman enclosure')
    return dict(proved=proved,precision=precision,reachable_action_signs=b['reachable_action_signs'],
                ambiguous_signs=b['ambiguous_signs'],policy_lower=pair(Fraction(lower,S)),policy_upper=pair(Fraction(hi,S)),
                global_lower=pair(Fraction(lower,S)),global_upper=pair(Fraction(upper,S)))


def snapshot(root,precision,policies):
    tmp=root/'policy-checkpoint.pending'
    with tmp.open('wb') as out:np.savez_compressed(out,precision=np.int32(precision),physical=policies[0],native=policies[1])
    tmp.replace(root/'policy-checkpoint.npz')


def do_search(root,models,seconds):
    clock=time.monotonic_ns();signal.signal(signal.SIGALRM,signal.SIG_DFL);signal.setitimer(signal.ITIMER_REAL,seconds)
    precision=80
    while True:
        results=[backward(c,precision) for c in models]
        snapshot(root,precision,[r[0] for r in results])
        if all(r[1]['ambiguous_signs']==0 for r in results):break
        precision+=max(32,min(256,precision//2))
    end=time.monotonic_ns()
    signal.setitimer(signal.ITIMER_REAL,0)



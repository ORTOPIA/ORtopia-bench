"""P0513 registered large-instance feasibility checks."""

from fractions import Fraction as F
import numpy as np
from contract513 import S

def replay_policy(a,action):
    n=len(a['beta'])
    if action.shape!=(n,) or action.dtype.kind not in 'iu' or not 0<=action.min()<=action.max()<=32:raise ValueError('Invalid review lengths')
    # Solve W = discounted same-cycle rent + discounted renewed W for each
    # period and beta. Review continuations are determined by actual arrivals.
    types=(a['beta']==1600000).astype('i8');codes=33*types+action;promise=[];T=[]
    for beta in (800000,1600000):
        for j in range(33):
            discount=F(64**j,65**j);stop_prob=discount**7
            f1=(1-discount)/(1-discount*(1-stop_prob))
            f2=(1-discount**2)/(2*(1-discount**2*(1-stop_prob)))
            promise.append(5*beta*f2);T.append(f1)
    ceil=lambda v:-((-v.numerator)//v.denominator)
    table=np.array([[ceil(w+u) for u in promise] for w in promise],dtype='i8')
    if np.any(table[codes,np.roll(codes,-1)]>a['cap']):raise ValueError('Exact paired promises exceed capital')
    rev=a['revenue'].astype('i8');val=F(5*int(rev.sum()))
    for c in np.unique(codes):
        ix=codes==c;g=2*int(rev[ix].sum())-7*int(a['beta'][ix].sum(dtype='i8'));val+=T[c]*g
    return val/(S*n)

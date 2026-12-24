"""Independent source parsing, interval arithmetic and exact full-master dual check."""
import hashlib,json,math,re
from collections import Counter
from pathlib import Path
import numpy as np
def obj(name):return json.loads(Path(name).read_bytes())
def independent_fill(capacity,hist,n):
    # Exhaustively maximize over grid intervals. Lower uses a realizable grid allocation;
    # upper uses the most favorable endpoints for the two increasing/decreasing terms.
    H=16;S=10**8;Q=capacity*H;q=np.arange(Q+1,dtype=np.int64);L=np.full(Q+1,S);U=L.copy();cert=[]
    for length in range(1,30):
        newL=np.zeros(Q+1,dtype=np.int64);newU=newL.copy()
        for d,count in hist:
            den=d*H;lo=newL*0;hi=lo.copy()
            for u in range(min(Q,den)+1):
                np.maximum(lo[u:],np.minimum(u*S//den,L[:Q+1-u]),out=lo[u:])
                best=(np.minimum(q[u:],min(u+1,den))*S+den-1)//den
                np.maximum(hi[u:],np.minimum(best,U[:Q+1-u]),out=hi[u:])
            newL+=count*lo;newU+=count*hi
        L=newL//n;U=(newU+n-1)//n;assert np.all(L<=U)
        cert.append([length,int(L[-1]),int(U[-1])])
        if U[-1]*10<9*S:break
        assert L[-1]*10>=9*S
    assert cert[-1][2]*10<9*S
    return len(cert)-1,cert,S
def verify_dual(cert,C,K):
    # D[a,b] stores an exact prefix ending at b with predecessor a. For the next
    # customer c, omit row a=c. A single row exclusion uses the two column minima.
    scale=cert['denominator'];y=np.asarray(cert['customer_price_ticks'],dtype=np.int64)
    n=len(y);A=C*scale;total=int(sum(map(int,y)))
    groups=cert.get('groups',[]);mu=cert.get('cut_price_ticks',[]);assert len(groups)==len(mu)
    for g,weight in zip(groups,mu):
        assert 0<weight and len(g)==len(set(g)) and min(g)>0 and max(g)<=n
        outside=np.ones(n+1,dtype=bool);outside[g]=False
        A[np.ix_(outside,g)]-=weight
        total+=weight*((len(g)+K-1)//K)
    INF=10**14
    assert 100*K*(int(np.max(np.abs(A)))+int(np.max(np.abs(y)))+1)<INF
    d=np.full((n+1,n),INF,dtype=np.int64);d[0]=A[0,1:]-y
    lows=[]
    for ell in range(1,K+1):
        lows.append(int(np.min(np.min(d,axis=0)+A[1:,0])))
        if ell==K:break
        best_idx=np.argmin(d,axis=0);ix=np.arange(n);b=d[best_idx,ix].copy()
        d[best_idx,ix]=INF;second=np.min(d,axis=0)
        next_=np.broadcast_to(b[:,None],(n,n)).copy()
        active=best_idx>0
        next_[ix[active],best_idx[active]-1]=second[active]
        next_+=A[1:,1:]-y[None,:];np.fill_diagonal(next_,INF);d[0]=INF;d[1:]=np.minimum(next_,INF)
    assert min(lows)>=0 and lows==cert['minimum_reduced_cost_by_length_ticks'],(lows,cert['minimum_reduced_cost_by_length_ticks'])
    value=-((-total)//scale);assert value==cert['lower_bound_seconds'];return value

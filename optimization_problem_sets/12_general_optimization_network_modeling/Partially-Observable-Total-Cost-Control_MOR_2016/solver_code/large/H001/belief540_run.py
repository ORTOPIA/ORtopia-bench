"""Real-time infinite POMDP search with information relaxation and finite-controller certificates."""
from fractions import Fraction as F
import json,math,os,signal,socket,time
from pathlib import Path
import numpy as np
import belief540 as m
from belief540_verify import replay
from core import save,sha


def snapshot(out,name,**arrays):
    tmp=out/(name+'.pending')
    with tmp.open('wb') as f:np.savez_compressed(f,**arrays)
    tmp.replace(out/name)


def search(out,d,a,seconds):
    start=time.monotonic_ns();signal.signal(signal.SIGALRM,signal.SIG_DFL);signal.setitimer(signal.ITIMER_REAL,seconds)
    tick=time.monotonic_ns
    n=d['public_modes'];bestlow=bestup=None;phase=0;last=-1e9
    sizes=[4,8,12,16,24,32,40,48,64,80,96,112,128]
    while True:
        g=sizes[min(phase,len(sizes)-1)];scale=min(4096,128*(1+phase))
        # Each grid is a new information relaxation and observable controller family.
        # Subsequent high-resolution passes change precision and the time of policy improvement.
        K=m.outcomes(a,g);shape=(n,g+1);L=np.zeros(shape,'i4');U=np.full((*shape,2),16*m.B*scale,'i4')
        P=np.zeros(shape,'u1');shift=phase%5
        for sweep in range(24+shift):
            improve=sweep in (0,7+shift,15+shift)
            if improve:
                proposed=np.empty_like(P);err=0
                for ids in m.blocks(n,g):
                    geo=m.geometry(d,a,ids);_,p=m.lower_backup(a,g,scale,L,geo,K);proposed[ids]=p
                    if sweep:err=max(err,int(np.max(m.upper_backup(a,g,scale,U,p,geo,K)-U[ids])))
                if err>0:
                    # Survival is 1/2; adding >=2*residual gives a supersolution
                    # for the new policy. A universal constant is a second valid cap.
                    np.add(U,2*err+2,out=U);np.minimum(U,16*m.B*scale,out=U)
                P=proposed
            for ids in m.blocks(n,g):
                geo=m.geometry(d,a,ids)
                lower,_=m.lower_backup(a,g,scale,L,geo,K);upper=m.upper_backup(a,g,scale,U,P[ids],geo,K)
                if np.any(lower<L[ids]) or np.any(upper>U[ids]):raise ValueError('Monotone certificate iteration failed')
                L[ids]=lower;U[ids]=upper
            lo=m.roots(d,g,scale,L);hi=m.roots(d,g,scale,U,True)
            if hi<lo:raise ValueError('Infinite value interval reversed')
            elapsed=(tick()-start)/1e9
            if bestlow is None or elapsed-last>=min(60.,seconds/6) or sweep==23+shift:
                changed=[]
                if bestlow is None or lo>bestlow:
                    snapshot(out,'belief-lower.npz',values=L,g=g,scale=scale);bestlow=lo;changed.append('lower')
                if bestup is None or hi<bestup:
                    snapshot(out,'solution.npz',values=U,action=P,g=g,scale=scale);bestup=hi;changed.append('upper')
                if changed: pass
                last=elapsed
        del L,U,P,proposed
        phase+=1


def outward(q,up):
    v=float(q)
    return math.nextafter(v,math.inf if up else -math.inf) if ((up and F(v)<q) or (not up and F(v)>q)) else v


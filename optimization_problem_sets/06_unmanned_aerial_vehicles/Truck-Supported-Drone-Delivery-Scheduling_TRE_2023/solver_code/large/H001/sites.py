"""Retune all rendezvous positions for a fixed airborne assignment using several
labels per road vertex. Maintains distinct visited stops on each truck."""
from window import *
@njit(cache=True)
def refine(r,o,L,T,F,due,cand,weights,guard):
    n,P=cand.shape;Q=len(weights)
    # Times of truck and two deliveries pending recovery, and actual cost.
    labels=np.full((2,P,Q,4),1e10)
    pred=np.full((n,P,Q),-1,np.int32)
    valid=np.zeros((2,P,Q),np.uint8)
    used=np.zeros((2,P,Q,16),np.int64)
    valid[0,0,0]=1;labels[0,0,0,:]=0.
    for i in range(1,L+1):
        w=i%2;prev=1-w;valid[w,:,:]=0
        f=o[i-1,0];g=o[i-1,1]
        x=o[i-2,0] if i>=2 else -1
        y=o[i-2,1] if i>=2 else -1
        end0=f>=0 and (i==L or o[i,0]!=f)
        end1=g>=0 and (i==L or o[i,1]!=g)
        for j in range(P):
            v=cand[i,j]
            if v<0:break
            best=np.full(Q,1e10)
            for h in range(P):
                u=cand[i-1,h]
                if u<0:break
                for m in range(Q):
                    if not valid[prev,h,m]:continue
                    if (used[prev,h,m,v//64]>>(v%64))&1:continue
                    t,a,b,z=labels[prev,h,m]
                    if f>=0 and x!=f:
                        a=t+F[u,f]
                        z+=.83*F[u,f]+1.95*max(a-due[f],0.)
                    if g>=0 and y!=g:
                        b=t+F[u,g]
                        z+=.83*F[u,g]+1.95*max(b-due[g],0.)
                    t+=T[u,v];z+=1.18*T[u,v]
                    if end0:t=max(t,a+F[v,f]);z+=.83*F[v,f]
                    if end1:t=max(t,b+F[v,g]);z+=.83*F[v,g]
                    clock=t
                    if f>=0 and not end0:clock+=guard*max(0.,a+F[v,f]-t)
                    if g>=0 and not end1:clock+=guard*max(0.,b+F[v,g]-t)
                    for l in range(Q):
                        score=z+weights[l]*clock
                        if score>=best[l]-1e-11:continue
                        best[l]=score
                        labels[w,j,l,0]=t;labels[w,j,l,1]=a;labels[w,j,l,2]=b;labels[w,j,l,3]=z
                        pred[i,j,l]=h*Q+m
            for l in range(Q):
                q=pred[i,j,l]
                if q<0:continue
                if l and q==pred[i,j,l-1]:continue
                valid[w,j,l]=1
                used[w,j,l,:]=used[prev,q//Q,q%Q,:]
                used[w,j,l,v//64]|=1<<(v%64)
    out=r.copy()
    b=0
    for i in range(L,0,-1):
        if b<0:return r.copy()
        out[i]=cand[i,b//Q]
        b=pred[i,b//Q,b%Q]
    return out


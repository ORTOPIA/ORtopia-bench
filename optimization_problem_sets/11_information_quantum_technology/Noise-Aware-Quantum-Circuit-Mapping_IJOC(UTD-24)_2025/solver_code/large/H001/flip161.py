"""Sparse elimination of all gate directions for fixed unordered physical placements."""
from base161 import *
from numba import njit
@njit
def add(J,N,Z,i,j,w):
    if abs(w)<1.e-10:return
    for h in range(Z[i]):
        if N[i,h]==j:
            J[i,h]+=w;return
    n=Z[i];N[i,n]=j;J[i,n]=w;Z[i]+=1
@njit
def erase(J,N,Z,i,j):
    for h in range(Z[i]):
        if N[i,h]==j:
            Z[i]-=1;N[i,h]=N[i,Z[i]];J[i,h]=J[i,Z[i]];return
    raise ValueError('missing interaction')
@njit
def orient(W,src,dst,P,Q,C,D,commit):
    n=len(W)
    H=np.empty(n);Z=np.zeros(n,np.int64)
    N=np.empty((n,5),np.int64);J=np.empty((n,5))
    val=0.
    for i in range(n):
        a,b=W[i,0],W[i,1]
        val+=C[a,b];H[i]=C[b,a]-C[a,b]
    for r in range(len(src)):
        i=src[r];j=dst[r];p=P[r];q=Q[r]
        a,b=W[i,p],W[i,1-p];x,y=W[j,q],W[j,1-q]
        v=D[a,x]
        val+=v
        H[i]+=D[b,x]-v;H[j]+=D[a,y]-v
        z=v+D[b,y]-D[b,x]-D[a,y]
        add(J,N,Z,i,j,z);add(J,N,Z,j,i,z)
    stack=np.empty(n,np.int64);ns=0
    order=np.empty(n,np.int64);forced=0
    alive=np.ones(n,np.bool_)
    for i in range(n):
        if Z[i]<=2:stack[ns]=i;ns+=1
    for k in range(n):
        if ns>0:
            ns-=1;i=stack[ns]
        else:
            # Only invoked when the residual graph has minimum degree 3.
            # Keep one current orientation fixed, never claim a lower bound.
            i=-1;largest=-1.e20
            for h in range(n):
                if alive[h] and H[h]>largest:i=h;largest=H[h]
            H[i]=1.e30;forced+=1
        order[k]=i;alive[i]=False
        for b in range(Z[i]):
            j=N[i,b];erase(J,N,Z,j,i)
        c=min(0.,H[i]);val+=c
        if 1<=Z[i]<=2:
            p=N[i,0];a=J[i,0];u=min(0.,H[i]+a)
            H[p]+=u-c
            if Z[i]==2:
                q=N[i,1];b=J[i,1];v=min(0.,H[i]+b)
                H[q]+=v-c
                link=min(0.,H[i]+a+b)+c-u-v
                before=Z[p];add(J,N,Z,p,q,link)
                add(J,N,Z,q,p,link)
                if Z[p]==before:
                    if Z[p]==2:stack[ns]=p;ns+=1
                    if Z[q]==2:stack[ns]=q;ns+=1
            elif Z[p]==2:stack[ns]=p;ns+=1
        elif Z[i]>2:
            for h in range(Z[i]):
                j=N[i,h]
                if Z[j]==2:stack[ns]=j;ns+=1
    if commit:
        X=np.zeros(n,np.int64)
        for k in range(n-1,-1,-1):
            i=order[k]
            d=H[i]
            for j in range(Z[i]):d+=X[N[i,j]]*J[i,j]
            if d<-1e-9:
                X[i]=1;W[i,0],W[i,1]=W[i,1],W[i,0]
    return val,forced
def topology():
    inv=np.empty((80,30),np.int64);pos=inv.copy()
    inv[np.arange(80)[:,None,None],G]=np.arange(1200).reshape(80,15,1)
    pos[np.arange(80)[:,None,None],G]=np.arange(2)
    return inv[:-1].ravel().copy(),inv[1:].ravel().copy(),pos[:-1].ravel().copy(),pos[1:].ravel().copy()
def pack(w):return np.ascontiguousarray(w[np.arange(80)[:,None,None],G].reshape(-1,2))
def unpack(W):
    y=np.empty((80,30),np.int64)
    y[np.arange(80)[:,None,None],G]=W.reshape(80,15,2)
    return y


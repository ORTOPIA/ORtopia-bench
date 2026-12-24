"""Solve P0439 within run.py's common budget. NumPy 1.26.4 / SciPy 1.13.1."""
import gzip,json,math
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix,diags,bmat
from scipy.sparse.linalg import splu
D=Path(__file__).resolve().parent
T=json.loads(gzip.decompress((D/'instance.json.gz').read_bytes()))
B=np.array(T['buses']);E=np.array(T['branches']);U=np.array([g[:9] for g in T['units']]);events=T['events']
n=len(B);m=len(E);ref=T['reference'];f,t=E[:,1:3].astype(int).T;gi=U[:,1].astype(int);area=B[:,1].astype(int)
gen_bus=np.bincount(gi,minlength=n)>0; pq=np.flatnonzero(~gen_bus);nr=np.delete(np.arange(n),ref)
tap=E[:,7]*np.exp(1j*np.deg2rad(E[:,8])); y=1/(E[:,4]+1j*E[:,5]);sh=1j*E[:,6]/2
ff=(y+sh)/abs(tap)**2+1j*E[:,9];tt=y+sh;ft=-y/tap.conj();tf=-y/tap
def at(bus,x):return np.bincount(bus,weights=x,minlength=n)
def segments(v):
    return (1000*v+4000*np.maximum(v-2,0)+995000*np.maximum(v-52,0)).sum()
def evaluating(ang,vm,pg,qlo,qhi,k,ispost):
    v=vm*np.exp(1j*ang)
    so=100*v[f]*np.conj(ff*v[f]+ft*v[t]);sd=100*v[t]*np.conj(tf*v[f]+tt*v[t])
    if k>=0:so[k]=sd[k]=0
    P=at(gi,pg)-B[:,2]-B[:,4]*vm**2-at(f,so.real)-at(t,sd.real)
    need=B[:,3]-B[:,5]*vm**2+at(f,so.imag)+at(t,sd.imag)
    Q=np.clip(need,qlo,qhi)-need
    lim=E[:,11 if ispost else 10];tr=E[:,3].astype(bool)
    excess=np.maximum(0,np.maximum(abs(so)-lim*np.where(tr,1,vm[f]),abs(sd)-lim*np.where(tr,1,vm[t])))
    return segments(abs(P))+segments(abs(Q))+segments(excess),P,Q
a0=np.rint(np.deg2rad(B[:,7]-B[ref,7])*1e8).astype(np.int32);v0=np.rint(B[:,6]*1e8).astype(np.int32)
flo=np.ceil(B[:,8]*1e8-.01).astype(int);cei=np.floor(B[:,9]*1e8+.01).astype(int)
p0=U[:,2].copy();lo0=at(gi,U[:,6]);hi0=at(gi,U[:,7])
vv=v0*1e-8*np.exp(1j*a0*1e-8);kv=np.arange(n)
Y=coo_matrix((np.r_[ff,ft,tf,tt,(B[:,4]+1j*B[:,5])/100],(np.r_[f,f,t,t,kv],np.r_[f,t,f,t,kv])),shape=(n,n)).tocsc()
V=diags(vv);VN=diags(vv/abs(vv));I=diags(Y@vv)
A=(1j*V@(I-Y@V).conj()).tocsc();M=(V@(Y@VN).conj()+I.conj()@VN).tocsc()
J=bmat([[A[nr,:][:,nr].real,M[nr,:][:,pq].real],[A[pq,:][:,nr].imag,M[pq,:][:,pq].imag]],format='csc')
fac=splu(J)
base_cost=sum(z[9][0][1]+((z[9][-1][1]-z[9][0][1])*(z[2]-z[4])/(z[5]-z[4]) if z[5]>z[4] else 0) for z in T['units'])
base=float(evaluating(a0*1e-8,v0*1e-8,p0,lo0,hi0,-1,False)[0])
# Each event stores an explicit integer state relative to the common base.
# Delta (MW) is rounded on a separate integer lattice before scoring.
def dispatch(j,kind):
    if kind=='branch':
        return p0,lo0,hi0,0
    eligible=(area[gi]==area[gi[j]]);eligible[j]=False
    target=p0[j]
    def addition(d):
        return np.where(eligible,np.clip(p0+d*U[:,8],U[:,4],U[:,5])-p0,0)
    l=0.;h=10000.
    if target>0:
        for _ in range(40):
            mid=(l+h)/2
            if addition(mid).sum()<target:l=mid
            else:h=mid
    else:h=0
    delta=int(round(h*1e6));pg=p0+addition(delta/1e6);pg[j]=0
    lo=lo0.copy();hi=hi0.copy();lo[gi[j]]-=U[j,6];hi[gi[j]]-=U[j,7]
    return pg,lo,hi,delta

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
records=[];batch=[];tot=initial=0.;improved=0
for k,(kind,j) in enumerate(events):
    out=j if kind=='branch' else -1
    pg,lo,hi,delta=dispatch(j,kind);aa=a0.copy();vm=v0.copy()
    score,P,Q=evaluating(aa*1e-8,vm*1e-8,pg,lo,hi,out,True)
    old=score
    if kind=='generator' and delta:
        alt=p0.copy();alt[j]=0
        z,R,S=evaluating(aa*1e-8,vm*1e-8,alt,lo,hi,out,True)
        # Preserve the coordinated response for the state search;
        # also retain the zero-response feasible fallback below.
        fallback=(z,alt)
    else:fallback=(score,pg)
    initial+=fallback[0]
    for iteration in range(5):
        vstep=fac.solve(np.r_[P[nr],Q[pq]]/100)
        if not np.all(np.isfinite(vstep)):break
        da=np.zeros(n);dv=np.zeros(n);da[nr]=vstep[:len(nr)];dv[pq]=vstep[len(nr):]
        # Eliminate arbitrary phase offsets; modest moves around the historical snapshot.
        da=np.clip(da,-.25,.25);dv=np.clip(dv,-.035,.035)
        updated=False
        for factor in (1.,.5,.2):
            ca=aa+np.rint(da*factor*1e8).astype(np.int32)
            cv=np.clip(vm+np.rint(dv*factor*1e8),flo,cei).astype(np.int32)
            z,R,S=evaluating(ca*1e-8,cv*1e-8,pg,lo,hi,out,True)
            if z<score-1e-5:
                aa,vm,score,P,Q=ca,cv,z,R,S;updated=True;break
        if not updated:break
    if fallback[0]<score:
        aa=a0;vm=v0;score=fallback[0];delta=0
    improved+=int(score+1e-5<fallback[0]);tot+=score;records.append(delta)
    batch.append(np.stack([aa-a0,vm-v0]).astype('<i4'))
    if len(batch)==64 or k+1==len(events):
        raw=np.stack(batch).tobytes();(D/f'states-{k//64:02}.i32.gz').write_bytes(gzip.compress(raw,compresslevel=4,mtime=0));batch=[]
solution=dict(angle_base_i32=a0.tolist(),voltage_base_i32=v0.tolist(),units_real_MW=p0.tolist(),delta_microMW=records,
 angle_rad_quantum='0.00000001',voltage_quantum='0.00000001',state_chunks='states-NN.i32.gz: up to 64 consecutive events, each two arrays of signed little-endian int32, angle then magnitude, added to the base.',
 lift='At each bus clamp required total reactive generation to surviving bounds. Allocate lower bounds first, then residual in unit source order. Compute exact AC flows, positive/negative bus residuals, shared maximum of terminal overloads, then cheapest penalty blocks. Outaged branch penalty blocks zero. Shunt controls zero. Convex affine cost interpolation at base P. Use clipped regional MW response with archived delta.')
(D/'solution.json').write_text(json.dumps(solution,separators=(',',':'))+'\n')
stats=dict(base_generation_cost=base_cost,base_penalty=base,post_penalty_mean=tot/len(events),objective=base_cost+.5*(base+tot/len(events)),frozen_voltage_zero_response_objective=base_cost+.5*(base+initial/len(events)),improved_states=improved)
(D/'solver-stats.json').write_text(json.dumps(stats,indent=2)+'\n');print(stats)
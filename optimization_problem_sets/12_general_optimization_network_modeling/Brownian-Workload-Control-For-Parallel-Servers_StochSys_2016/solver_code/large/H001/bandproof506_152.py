"""Deterministic numerical comparison for P0506-large.
For n equal independent Brownian coordinates choose K=1+L*d cells in
time. Dominate any ordered path by the sum of the respective cell maxima.
A row choosing cell h pays the first maximum plus increments 1 through h;
an increment is the next cell's maximum above its starting value minus
the current cell's terminal drawdown. Each increment index is used by
a prefix of rows. Partition these d*L increments into L successive bands
of d. Retain nested prefixes inside each band, allow different bands
to choose their own boundaries. By linearity no independence of bands
is necessary. Each band touches d+1 cells. The expected first-cell cost
is n/sqrt(2K). If B_d(n) is a bound on the band gain for unit cells
(including the factor E sqrt(T)=sqrt(pi)/2), then
  f(n) <= (n/sqrt(2)+L*B_d(n))/sqrt(1+L*d).
We compute B_d with monotone dynamic programming for d=3 or 4, with
an optional finite penalty on upward moves (an upper relaxation).
Barycentric rounding on the joint maximum/drawdown kernel and tail
allowance are as in brown150. One positive M term per increment can
lose at most its stop-loss tail from clipping. Clipping negative V
terms can only increase the maximum. A finite penalty also allows
extra increases with a fee, hence the same bound holds for ordered
paths. The Bellman operator is monotone and commutes with constants.
An upper bound on the largest one-step difference extends every
subsequent value. Float computations include outward numerical slack.

The repeated boundary still shares a consistency constraint. For a row
with any cell label, in adjacent bands i and i+1 the indicator of the
last choice in i equals the indicator of a strictly positive choice in
i+1 or exceeds it, because the bands share one cell. Add the nonnegative
difference times a fixed bonus. In band 1 reward the last label. In
intermediate bands charge every interior label. In the final band reward
the first label and subtract one bonus per row. By reversing rows and
time, with the common terminal value subtracted from each path (zero
mean), the expected final reward equals that of band 1. Increasing
transitions remain increasing after this double reversal. For L bands
of d increments each this gives n/sqrt(2) plus twice the end-band gain
plus (L-2) middle-band gains minus n bonuses, all divided by sqrt(1+Ld).
For L=1 use the unmodified gain. Gains include E sqrt(T). An auxiliary
residual sequence in the comparison of brown150 may have k-1 increases.
Every projected band has at most k-1 increases. For this use add at most
L*(k-1)*cap*step*sqrt(pi)/2 before division. All bands or projections
refer to a single underlying feasible ordered path before maximization.
The tilts do not require independent band rewards. The previous
equal-coordinate recursive majorization and the positive integration over
coefficient thresholds are then applied unchanged. This is a bound for
the original expected cost, not a Monte Carlo quantile.

"""
import os,sys,json,time,math,hashlib
from pathlib import Path as P
import numpy as np
import brown150 as old
from scipy.fft import rfftn,irfftn,next_fast_len
def gain(N,d,delta,L,cap,bonus,mid,stop=110):
 M,tail=old.lattice(delta,L)
 vals=M.sum(1);size=next_fast_len(2*L+cap+1)
 dims=(size,)*d
 assert size**d<2**31 and abs(M.sum()-1)<1.e-12
 # Each independent cell contributes to two neighboring differences.
 # Fourier factors broadcast in d dimensions.
 from scipy.fft import fftn,fft,rfft,rfftn
 F=fft(vals[::-1],size).reshape((size,)+(1,)*(d-1))*rfft(vals,size)
 for i in range(d-1):
  p=fftn(M[:,::-1],s=(size,size))if i<d-2 else rfftn(M[:,::-1],s=(size,size))
  F=F*p.reshape((1,)*i+p.shape+(1,)*(d-2-i))
 assert F.shape==dims[:-1]+(size//2+1,) and abs(F.flat[0]-1)<1e-9
 axes=np.ogrid[tuple(slice(0,size)for j in range(d))]
 A=[];a=0
 for j in axes:a=a+j.astype(np.int16)-L-cap;A.append(a)
 if bonus:
  if mid:
   for j in range(d):A[j]=A[j]-bonus
  A[-1]=A[-1]+bonus
 top=[None]*d;b=-32000
 for j in reversed(range(d)):
  b=np.maximum(b,A[j]);top[j]=b
 v=np.maximum(0,b)
 addr=np.zeros(dims,dtype=np.int32);prev=0
 for b in top:
  gap=np.minimum(cap,v-b)
  addr*=size;addr+=cap+prev-gap;prev=gap
 del top,A,b,a,gap
 # Integer inverse image of all nonnegative gap increments with sum <=cap
 can=np.zeros(dims,dtype=np.int16)
 for j in axes:can+=np.maximum(0,cap-j).astype(np.int16);can+=((j>cap)*(cap+1)).astype(np.int16)
 states=np.flatnonzero(can<=cap)
 del can
 origin=((size**d-1)//(size-1))*cap
 assert origin==states[-1] and addr.max()<size**d
 cur=np.zeros(dims)
 block=[0.];factor=delta*math.sqrt(math.pi)/2
 extra=d*tail*math.sqrt(math.pi)/2+3.e-7
 for step in range(1,N+1):
  rhs=cur.ravel()[addr];rhs+=v
  ff=rfftn(rhs,overwrite_x=True);del rhs
  ff*=F.conj()
  val=irfftn(ff,s=dims,overwrite_x=True).ravel()[states]
  del ff
  deltaV=val-cur.ravel()[states]
  block.append(step*extra+factor*val[-1])
  if step==N or step>=stop or np.ptp(deltaV)<1.e-8:
   slope=extra+np.max(deltaV)*factor+1.e-7
   block.extend(block[-1]+slope*np.arange(1,N-step+1))
   break
  cur.ravel()[states]=val
 assert len(block)==N+1
 return np.array(block),slope

from brown150 import kernel
def improved(N,rows,cut):
 l=np.geomspace(.001,4.,220)
 g,t=kernel(np.ones_like(l),l,35)
 vals=[(f,l) for f,y,l in rows]
 F=[0.];v=np.zeros_like(g)
 for n in range(1,N+1):
  k=np.arange(1,n+1)
  v=g+np.einsum('abc,ac->ab',t,v)
  total=n/2+np.sqrt(np.pi)/2*np.min(v[:,0]+(k[:,None]-1)*l,axis=1)
  total=np.minimum(total,np.min([r[n]+(k-1)*u for r,u in vals],axis=0))
  ub=(np.sqrt(n)*np.array(F)+np.minimum(total,n/np.sqrt(2)))/np.sqrt(k)
  F.append(min(cut[n],vals[-1][0][n],ub.min())+1.e-8)
 return np.asarray(F)

def curves(N,d,step,L,cap,bonus,stop=85):
 end,re=gain(N,d,step,L,cap,bonus,False,stop)
 mid,rm=(end,re)if not bonus else gain(N,d,step,L,cap,bonus,True,stop)
 n=np.arange(N+1);c=step*np.sqrt(np.pi)/2
 out=[]
 for j in range(1 if not bonus else 2,30):
  scale=math.sqrt(d*j+1)
  f=(n/np.sqrt(2)+2*end+(j-2)*mid-n*bonus*c)/scale
  upper=(1/np.sqrt(2)+2*re+(j-2)*rm-bonus*c)/scale
  assert min(f)>-1.e-7 and upper>0
  out.append((f+1.e-6,upper+1.e-7,cap*c*j/scale))
 return out
def fold(d,a,rows,cut):
 root=P(os.environ['OR_ROOT']);sys.path.insert(0,str(root/'hard'))
 import brownian506 as model
 assert d['problem']=='P0506' and d['discount']==1 and all(model.structure(d,a).values())
 mu,var,alpha=model.moments(a)
 m=mu/model.Q;b=np.sqrt(var/model.Q);p=alpha/model.A
 assert len(m)>90001 and 0<p.min()<=p.max()<1. and p.max()**len(p)<1.e-15
 R,S,U=old.arr(m,b,p)
 N=len(rows[0][0])-1
 assert len(cut)==N+1 and N>=100
 cut=np.minimum(cut,np.min([r[0]for r in rows],axis=0))
 # Keep all usable reset penalties. A penalty may be dropped at any
 # length if another already has no greater total for all k.
 units=improved(N,rows,cut)
 ff=[(f,h)for f,h,lam in rows];l=np.array([lam for f,h,lam in rows])
 best,_=old.coarse(b,p,S,U,m,units,ff,l)
 return dict(upper_bound=float(best[0])+3.,blocks=best[1],equal=units.tolist(),numeric_padding=3.)

def bound(d,a):
 N=185
 ms=np.r_[1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,36,39,42]
 rows=[(*old.expand3(N,.121,33,int(j)),j*.121*np.sqrt(np.pi)/4)for j in ms]
 for q in (4,7,10,14,18,23,28):
  rows.append(curves(N,4,.26,16,q,0,90)[0])
  print("five-cell residual support",q,flush=True)
 options=curves(N,4,.31,13,42,1,116)
 cut=np.min([v[0]for v in options],axis=0)
 res=fold(d,a,rows,cut)
 res.update(method="Monotone prefix bands with consistency charges and five-cell residual supports",
  policy="Minimal causal full-cycle Brownian regulator",optimal_policy_proved=True,global_optimum_proved=False,
  proof=__doc__+"\n"+old.__doc__,formal_interval_arithmetic=False)
 return res
if __name__=="__main__":
 n,fi,fo,_=sys.argv[1:]
 assert n=='P0506-large'
 src=P(fi);npz=src.with_name('data.npz')
 sha=[hashlib.sha256(p.read_bytes()).hexdigest() for p in (src,npz)]
 assert json.loads((P(os.environ["OR_ROOT"])/'jobs.json').read_bytes())[n]['sha']==sha
 with np.load(npz,allow_pickle=False)as z:res=bound(json.loads(src.read_bytes()),dict(z))
 P(fo).with_name('brownian_proof.json').write_text(json.dumps(res,allow_nan=False))
 for item in ('proof','equal'):res.pop(item)
 res.update(replay=True,inputs=sha,instance_sha256=sha[0],case_key=n)
 with P(fo).open('x')as out:json.dump(res,out,allow_nan=False)
 print(n,res,flush=True)

"""Incidence-block search and dual pricing, with explicit full-model recertification."""
import os,time,sys,json,inspect,math,gc,traceback
from pathlib import Path as P
from types import SimpleNamespace
import numpy as np
import scipy.sparse as sp

def matrices(env,A,cost,sense,rhs,types,ub=None,maximize=False,qobj=None,lb=None):
 return SimpleNamespace(A=A.tocsr(),c=np.array(cost,dtype=float),op=np.array(sense,dtype='S1'),b=np.array(rhs,dtype=float),typ=np.array(types,dtype='S1'),ub=ub,lb=lb,maximize=maximize,qobj=qobj,ObjCon=0.,Params=SimpleNamespace())
def extract(n,d,a,mod):
 mod.csc_model=matrices
 blocks=[]
 m,cb,reader=mod.build(None,d,a)
 assert cb is None
 return m,reader,[]
def strengthen(m,blocks):
 # Inscribed normals guarantee support inequalities for each thermal circle.
 ext=[];right=[];N=m.A.shape[1]
 for i,j,r,k in blocks:
  i=i.ravel();j=j.ravel();M=len(i)
  if k is not None:assert np.all(m.lb[k]>=0)
  for x,y in ((.6,.8),(-.6,.8),(.6,-.8),(-.6,-.8)):
   co=[i,j];v=[x,y]
   if k is not None:co.append(k);v.append(-1.-1e-12)
   ext.append(sp.csr_matrix((np.tile(v,M),np.column_stack(co).ravel(),np.arange(M+1,dtype='i4')*len(v)),shape=(M,N)))
   right.append(np.zeros(M) if r is None else np.abs(r.ravel())*(1+1e-12)+1e-11)
 if ext:
  m.A=sp.vstack([m.A]+ext,format='csr');m.b=np.concatenate([m.b]+right)
  m.op=np.r_[m.op,np.full(len(m.b)-len(m.op),b'<')]
def propagate(A,b,op,l,u,integer):
 # For each target column remove its own minimal contribution. Handles rows
 # where ALL minima are finite as well as rows with one open minimum.
 M,N=A.shape
 for iteration in range(7):
  changed=0
  for sg in (1,-1):
   for i in range(0,M,45000):
    j=min(M,i+45000);p=A.indptr[i:j+1];a0=p[0];a1=p[-1];ix=A.indices[a0:a1]
    v=A.data[a0:a1]*sg;cnt=np.diff(p)
    ids=np.repeat(np.arange(j-i,dtype='i4'),cnt)
    amin=np.where(v>0,l[ix],u[ix])*v
    inf=np.isneginf(amin);amin[inf]=0.
    num=np.bincount(ids,inf,minlength=j-i)
    act=op[i:j]!=(b'>' if sg>0 else b'<')
    act&=(num<=1)&(cnt<50000)
    mask=(num[ids]==inf)&act[ids]
    if not mask.any():continue
    sabs=np.bincount(ids,np.abs(amin),minlength=j-i)
    rem=b[i:j]*sg-np.bincount(ids,amin,minlength=j-i)
    rem+=1.e-9*(1+np.abs(b[i:j])+sabs)
    val=(rem[ids[mask]]+amin[mask])/v[mask];k=ix[mask];pos=v[mask]>0
    ints=integer[k]
    val[ints&pos]=np.floor(val[ints&pos]);val[ints&~pos]=np.ceil(val[ints&~pos])
    test=pos&(val<u[k]);changed+=test.sum();np.minimum.at(u,k[test],val[test])
    test=(~pos)&(val>l[k]);changed+=test.sum();np.maximum.at(l,k[test],val[test])
  assert np.all(l<=u)
  print('propagate',iteration,changed,'open',np.isinf(u).sum()+np.isinf(l).sum(),flush=True)
  if not changed:break

def poly(g,q,l,u):
 x=np.where(q>0,np.clip(-g/np.where(q>0,2*q,1),l,u),np.where(g<0,u,l))
 x=np.where((q==0)&(g==0),0,x)
 v=(g+q*x)*x
 mask=q<0
 if mask.any():
  L=l[mask];U=u[mask];gl=g[mask];ql=q[mask]
  v[mask]=np.minimum((gl+ql*L)*L,(gl+ql*U)*U)
 return v
def pressure(V,g,Q,l,u):
 # Eliminate p^2 and x|x| exactly inside the dual subproblem.
 assert all((Q[V[k]]==0).all() for k in ['psq','r','hd','ax','ad'])
 p=V['p'];q=V['q']
 val=poly(g[p],Q[p]+g[V['psq']],l[p],u[p]).sum()+poly(g[q],Q[q],l[q],u[q]).sum()
 for a,b,c in [('x','ax','r'),('dp','ad','hd')]:
  i=V[a];j=V[b];k=V[c]
  assert (l[i]<=0).all() and (u[i]>=0).all()
  val+=np.minimum(poly(g[i]+g[j],Q[i]+g[k],np.zeros(len(i)),u[i]),poly(g[i]-g[j],Q[i]-g[k],l[i],np.zeros(len(i)))).sum()
 assert sum(len(v)for v in V.values())==len(g)
 return val

def run(E):
 n,d,a,mod,job,plan,root,R,deadline,z,accept,bound,sgn=[E[k] for k in ('n','d','a','mod','job','plan','root','R','deadline','z','accept','bound','sign')]
 rng=np.random.default_rng(int(n[1:5])+23000+int(os.environ['OR_ATTEMPT']))
 orig=R/'starts'/(n+'.npz')
 if orig.exists():
  try:
   with np.load(orig,allow_pickle=False)as zz:accept(dict(zz))
  except Exception as e:print('start refused',repr(e))
 print('assembly',plan['module'],flush=True)
 m,reader,extra=extract(n,d,a,mod);gc.collect()
 assert m.A.shape==(plan['dims']['linear'],plan['dims']['variables'])
 if isinstance(extra,list)and extra:strengthen(m,extra)
 A=m.A;A.sum_duplicates();A.eliminate_zeros();A.sort_indices()
 M,N=A.shape
 assert m.maximize==(sgn==-1)
 c=m.c*sgn;b=m.b;B=float(m.ObjCon)*sgn
 l=np.zeros(N)if m.lb is None else np.broadcast_to(np.asarray(m.lb,float),(N,)).copy()
 u=np.full(N,np.inf)if m.ub is None else np.broadcast_to(np.asarray(m.ub,float),(N,)).copy()
 l[l<=-1e20]=-np.inf;u[u>=1e20]=np.inf
 binary=m.typ==b'B';u[binary]=np.minimum(u[binary],1.);l[binary]=np.maximum(l[binary],0.)
 assert set(np.unique(m.typ))<={b'B',b'I',b'C'} and (l<=u).all()
 integer=m.typ!=b'C'
 Q=np.zeros(N)
 if m.qobj is not None:
  coef,(i,j)=m.qobj;assert np.array_equal(i,j)
  np.add.at(Q,i,sgn*coef)
 assert np.min(Q)>=0
 le=m.op==b'<';ge=m.op==b'>'
 assert ((m.op==b'=')|le|ge).all()
 print('matrix',A.shape,A.nnz,'open',np.isinf(u).sum(),np.isinf(l).sum(),flush=True)
 propagate(A,b,m.op,l,u,integer)
 AT=A.T
 def check(x):
  if x.shape!=(N,) or reader is None or not np.isfinite(x).all():return False
  if np.any(x>u+1e-6)or np.any(x<l-1e-6)or np.any(np.abs(x[integer]-np.rint(x[integer]))>1.e-6):return False
  err=A@x-b
  if np.max(np.where(le,err,np.where(ge,-err,abs(err))))>1.e-5:return False
  try:
   raw=sgn*(B+(c+Q*x)@x)
   if 'objective'in z and sgn*(raw-z['objective'])>=-1e-7:return False
   return accept(reader(x),raw)
  except Exception as e:print('reject candidate',str(e)[:100]);return False
 seed=None
 if reader is not None:
  for f in reversed(sorted((root/'runs').glob(n+'_*/warm.npz'))):
   with np.load(f,allow_pickle=False) as fz:w=fz['x'].astype(float)
   if check(w):seed=w;print('seed',str(f),flush=True)
  if orig.exists():
   q=dict(np.load(orig,allow_pickle=False))
   if 'v'in q and q['v'].size==N:seed=q['v'].astype(float)
  if seed is None:
   w=np.clip(np.zeros(N),l,u)
   if check(w):seed=w
 print('seed available',seed is not None,flush=True)
 if seed is not None:
  v=mod.verify(d,a,reader(seed));assert v['passed'] and abs(v['objective']-z['objective'])<=1e-4
 AA=abs(A)
 row=np.asarray(AA.sum(axis=1)).ravel();col=np.asarray(AA.sum(axis=0)).ravel()
 counts=np.bincount(A.indices,minlength=N)
 assert max(counts)<1e8
 finite=np.isfinite(l)&np.isfinite(u)
 def certify(y,step):
  assert np.all(y[le]>=0)and np.all(y[ge]<=0)
  g=c+AT@y
  mag=abs(c)+AA.T@abs(y);err=(counts+5)*5.e-15*mag
  if not finite.all():
   # Zero terms with zero magnitude are exactly zero. No use of artificial finite caps.
   if ((g-err<0)&np.isposinf(u)).any() or ((g+err>0)&np.isneginf(l)).any():return
  else:phi=poly(g,Q,l,u).sum()
  lm=np.where(np.isfinite(l),abs(l),0.);um=np.where(np.isfinite(u),abs(u),0.)
  span=np.maximum(lm,um)
  if np.any((Q>0)&~finite):return
  # Finite-side endpoint bounds and a forward error allowance for floating summation.
  safety=abs(B)+1+abs(b)@abs(y)+(mag+Q*span)@span
  val=B+phi-b@y-(err@span+1e-10*safety)
  if not math.isfinite(val)or ('bound'in z and val<=sgn*z['bound']):return
  if 'objective'in z and val>sgn*z['objective']:raise ArithmeticError('recheck prices')
  np.savez_compressed('cert23.tmp.npz',multipliers=y);P('cert23.tmp.npz').replace('cert23.npz')
  bound(sgn*val,dual_step=step,dual_sha256=E['sha'](P('cert23.npz')))
 def patch(x,g,it):
  from scipy.optimize import milp,Bounds,LinearConstraint
  if Q.any()or reader is None:return x
  act=np.flatnonzero((abs(x)>1e-6)&(u>l))
  if not len(act):return x
  # Destroy complete assignment/resource rows, keep all incident alternatives,
  # include affected incumbent columns and every constraint touching the block.
  count=min([6,24,52,130,270][it%5],len(act))
  if it%3==0:
   pick=act[np.argpartition(g[act]*x[act]*rng.uniform(.5,1.5,len(act)),-count)[-count:]]
  else:
   start=int(rng.integers(0,len(act)-count+1));pick=act[start:start+count]
  rows=A[:,pick].nonzero()[0];rows=np.unique(rows)
  if not len(rows):return x
  rows=rows[np.diff(A.indptr)[rows]<=max(40,8000//count)]
  if not len(rows):return x
  free=np.unique(A[rows].indices)
  if len(free)>26000:free=np.union1d(pick,rng.choice(free,26000,replace=False))
  sub=A[:,free];idx=np.unique(sub.nonzero()[0])
  if len(idx)>105000 or sub.nnz>920000:return x
  if it%2==0:
   other=np.unique(A[idx].indices)
   other=other[abs(x[other])>1e-7]
   if len(other)<3500:
    free=np.union1d(free,other);sub=A[:,free];idx=np.unique(sub.nonzero()[0])
  rowmat=sub[idx];rhs=b[idx]-(A@x)[idx]+rowmat@x[free]
  cons=LinearConstraint(rowmat,np.where(le[idx],-np.inf,rhs),np.where(ge[idx],np.inf,rhs))
  cap=min(deadline-time.time()-6,18.+8*(it%6))
  if cap<.3:return x
  ans=milp(c[free],integrality=integer[free],bounds=Bounds(l[free],u[free]),constraints=cons,options={'time_limit':cap,'node_limit':600,'mip_rel_gap':1e-6})
  if ans.x is None:return x
  trial=x.copy();trial[free]=ans.x;trial[integer]=np.rint(trial[integer])
  if sgn*(B+c@trial-sgn*z['objective']) * sgn< -1e-6 and check(trial):
   np.savez_compressed('warm.npz',x=trial);return trial
  return x
 # Diagonal equilibration and dynamic pricing. Never certify the reduced problems.
 print('pricing',flush=True)
 y=np.zeros(M)
 for f in (root/'runs').glob(n+'_*/row_prices.npz'):
  with np.load(f,allow_pickle=False)as zz:
   if 'y'in zz and zz['y'].shape==(M,)and np.isfinite(zz['y']).all():y=-zz['y'];break
 y[le]=np.maximum(0,y[le]);y[ge]=np.minimum(0,y[ge])
 certify(y,0)
 x=seed.copy() if seed is not None else np.clip(np.zeros(N),l,u)
 # Ruiz balancing avoids suppressing rows with a few very large coefficients.
 D=np.ones(N);H=np.ones(M)
 for _ in range(3):
  H=1/np.sqrt(np.maximum(1e-14,AA@D*H))*H
  D=1/np.sqrt(np.maximum(1e-14,AA.T@H*D))*D
 scale=max(.0001,min(5000,float(np.median(abs(c[c!=0]))) if np.any(c)else 1.))
 sx=.91*D/np.maximum(1e-9,AA.T@H);sy=.91*H/np.maximum(1.e-9,AA@D)
 avg=y.copy();k=0;patchid=0;last=time.time();nextdual=last+40
 while time.time()<deadline:
  if k%130==0:
   ratio=scale*[1,.15,4,.5,1.8][(k//130)%5]
   tx=sx/ratio;ty=sy*ratio;den=1+2*Q*tx
   if k:y=.2*y+.8*avg
  k+=1
  x0=x;x=np.clip((x-tx*(c+AT@y))/den,l,u)
  y+=ty*(A@(2*x-x0)-b)
  y[le]=np.maximum(0,y[le]);y[ge]=np.minimum(0,y[ge])
  avg+=(y-avg)/min(k,200)
  if k in (2,20) or k%130==0 or time.time()>nextdual:
   certify(avg,k);certify(y,k)
   print('price iteration',k,'blocks',patchid,'seconds left',round(deadline-time.time()),flush=True);nextdual=time.time()+65
   if seed is None and reader is not None and not Q.any():
    trial=x.copy();trial[integer]=np.rint(trial[integer])
    if check(trial):seed=trial
  if seed is not None and not Q.any() and (k==1 or k%30==0 or time.time()-last>36):
   seed=patch(seed,c+AT@avg,patchid);patchid+=1;last=time.time()


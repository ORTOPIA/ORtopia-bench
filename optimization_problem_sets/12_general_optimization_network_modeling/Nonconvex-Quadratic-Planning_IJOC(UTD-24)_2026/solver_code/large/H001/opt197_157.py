import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMBA_NUM_THREADS'):os.environ[k]='1'
import json,numpy as np,io,base64,time
from pathlib import Path as P
def seed():
 s=json.loads(P('theory157/P0197-large/original.json').read_bytes())
 return dict(np.load(io.BytesIO(base64.b64decode(s['npz_base64']))))
src=P('inputs31/P0197-large/instance.json')
d=json.loads(src.read_bytes());a=dict(np.load(src.with_name('data.npz')))
s=seed();x=s['x'];z=s['partition'];w=s['pair_moment'];i,j=a['edges'].T
t=a['breakpoint'];L=z*t;H=t+z*(1-t)
lo=np.maximum(L[i]*x[j]+L[j]*x[i]-L[i]*L[j],H[i]*x[j]+H[j]*x[i]-H[i]*H[j])
hi=np.minimum(L[i]*x[j]+H[j]*x[i]-L[i]*H[j],H[i]*x[j]+L[j]*x[i]-H[i]*L[j])
W=np.where(a['edge_cost']>=0,lo,hi)
def test(x,w):
 b=np.bincount(a['pool'],weights=a['resource']*x);h=b+np.bincount(a['edge_pool'],weights=a['pair_resource']*w)
 print('val',a['linear']@x+a['curvature']@x**2+a['edge_cost']@w,'bad',np.sum(b<a['low']-1e-7),np.sum(h>a['high']+1e-7),'missing',np.maximum(a['low']-b,0).sum(),np.maximum(h-a['high'],0).sum(),'slack',np.percentile(a['high']-h,[0,10,50,90,100]))
r=a['resource'];p=a['pool'];q=a['edge_pool'];c=a['curvature'];cost=a['edge_cost'];e=a['pair_resource'];m=x.size;G=len(a['low'])
def grad(x):return a['linear']+np.bincount(i,weights=cost*x[j],minlength=m)+np.bincount(j,weights=cost*x[i],minlength=m)
def base(x):return np.bincount(p,weights=r*x)
def bank(x,w):return base(x)+np.bincount(q,weights=e*w)
def vals(x):
 z=(x>=t).astype('i8');L=z*t;H=t+z*(1-t)
 return np.where(cost>=0,np.maximum(L[i]*x[j]+L[j]*x[i]-L[i]*L[j],H[i]*x[j]+H[j]*x[i]-H[i]*H[j]),np.minimum(L[i]*x[j]+H[j]*x[i]-L[i]*H[j],H[i]*x[j]+L[j]*x[i]-H[i]*L[j]))
def obj(x,w):return a['linear']@x+c@x**2+cost@w
def repair(x,avail):
 b=grad(x);l=np.zeros(G);u=np.full(G,100.)
 for loop in range(48):
  h=(l+u)*.5
  y=np.where(avail,np.maximum(x,np.minimum(1.,(h[p]*r-b)/(2*c))),x)
  good=base(y)>=a['low']+1e-5
  u=np.where(good,h,u);l=np.where(good,l,h)
 return y
def initial(x):
 avail=(base(x)<a['low']+1e-6)[p]
 for it in range(40):
  y=repair(x,avail);w=vals(y)
  bad=(bank(y,w)>a['high']-1e-7)[q]
  if not bad.any():return y.copy()
  avail[i[bad]]=False;avail[j[bad]]=False
 raise RuntimeError
y=initial(x);test(y,vals(y))
from numba import njit
from pathlib import Path as P
n=len(x);ind=np.argsort(np.r_[i,j]);nei=np.r_[j,i][ind];edge=ind%len(i)
off=np.r_[0,np.bincount(np.r_[i,j]).cumsum()]
@njit
def sweep(y,w,sl,su,params,seed,mode):
 t,r,p,q,c,cost,e,linear,off,nei,edge,group=params
 np.random.seed(seed)
 n=len(y);D=np.zeros(len(sl));seen=np.full(n,-1);target=np.zeros(n)
 subset=np.zeros(32,np.int64);point=np.zeros(32);best=np.zeros(32)
 gain=0.;num=0;tag=0
 for u in np.random.permutation(n):
  Dg=0.
  if mode==-1 and (y[u]<1e-6 or sl[p[u]]>1.7):continue
  for h in range(32 if mode==-1 else off[u+1]-off[u]):
   v=group[p[u],h] if mode==-1 else nei[off[u]+h]
   if mode==-1 and (v==u or y[v]>1.-1e-6):continue
   if mode==0 and h>0:break
   if mode==1 and v<=u:continue
   tag+=1;seen[u]=tag;subset[0]=u;size=1;target[u]=1. if y[u]<=.5 else 0.
   if mode!=0:
    seen[v]=tag;subset[1]=v;size=2;target[v]=1. if y[v]<=.5 else 0.
   if mode>=2:
    # Extend through adjacent signed interactions.
    for b in range(mode):
     z=subset[np.random.randint(size)];m=off[z]+np.random.randint(off[z+1]-off[z]);v=nei[m]
     if seen[v]==tag:continue
     if y[v]<.5:to=1.
     else:to=0.
     if cost[edge[m]]*(to-y[v])*(target[z]-y[z])>=0:continue
     subset[size]=v;seen[v]=tag;target[v]=to;size+=1
    if size<3:continue
   score=-1.e-8
   cnt=0
   tries=20 if mode==0 else (14 if mode==1 else 7)
   for trial in range(tries+1):
    if trial==tries:
     if score>=-1.1e-8:break
     for z in range(size):point[z]=best[z]
    else:
     for z in range(size):
      z0=subset[z]
      if mode==-1:
       frac=trial/6.
       sub=min(y[u],(sl[p[u]]+(1-y[v])*r[v]-2e-6)/r[u])
       if z==0:lev=max(0.,y[u]-frac*sub)
       else:lev=min(1.,y[v]+max(0.,frac*sub*r[u]-sl[p[u]]+2e-6)/r[v])
      elif mode==0:
       lev=trial/19.
       if trial==1:lev=t[z0]
       if trial>=15:lev=min(1.,max(0.,y[z0]+(.006 if trial%2 else -.006)*(1 if trial<17 else 4)))
       lev=max(lev,y[z0]-sl[p[z0]]/r[z0]+1e-8)
      elif trial<5:
       eta=trial/4.
       lev=target[z0]+eta*(t[z0]-target[z0])
      elif trial<7:
       lev=.5*(t[z0]+y[z0]) if trial==5 else t[z0]*.2+y[z0]*.8
      else:
       lev=(np.random.randint(9))/8.
      point[z]=min(1.,max(0.,lev))
    ok=True;val=0.
    for z in range(size):
     ii=subset[z];xi=point[z];dx=xi-y[ii];sg=p[ii]
     val+=dx*(linear[ii]+c[ii]*(xi+y[ii]))
     if trial==tries:sl[sg]+=dx*r[ii];su[sg]-=dx*r[ii]
     elif mode!=-1 and sl[sg]+dx*r[ii]<2e-7:ok=False
     D[sg]+=dx*r[ii]
     li=0. if xi<t[ii] else t[ii];ui=t[ii] if xi<t[ii] else 1.
     for b in range(off[ii],off[ii+1]):
      jj=nei[b];a=edge[b]
      if seen[jj]==tag:
       if jj<ii:continue
       for h2 in range(size):
        if subset[h2]==jj:xj=point[h2];break
      else:xj=y[jj]
      lj=0. if xj<t[jj] else t[jj];uj=t[jj] if xj<t[jj] else 1.
      if cost[a]>0:vv=max(li*xj+lj*xi-li*lj,ui*xj+uj*xi-ui*uj)
      else:vv=min(li*xj+uj*xi-li*uj,ui*xj+lj*xi-ui*lj)
      diff=vv-w[a];val+=cost[a]*diff
      D[q[a]]+=e[a]*diff
      if trial==tries:w[a]=vv;su[q[a]]-=e[a]*diff
    for z in range(size):
     ii=subset[z]
     if trial!=tries:
      if su[p[ii]]-D[p[ii]]<1e-7:ok=False
      if sl[p[ii]]+sum_delta(p[ii],p,r,y,point,subset,size)<1e-7:ok=False
     D[p[ii]]=0.
     for b in range(off[ii],off[ii+1]):
      g=q[edge[b]]
      if trial!=tries and su[g]-D[g]<1e-7:ok=False
      D[g]=0.
    if trial==tries:
     for z in range(size):y[subset[z]]=point[z]
     gain+=val;num+=1
    elif ok and val<score:
     score=val
     for z in range(size):best[z]=point[z]
 return gain,num
@njit
def sum_delta(g,p,r,y,point,subset,size):
 a=0.
 for j in range(size):
  u=subset[j]
  if p[u]==g:a+=r[u]*(point[j]-y[u])
 return a
def emit(y):
 w=vals(y)
 assert np.min(base(y)-a['low'])>=-1.e-7 and np.min(a['high']-bank(y,w))>=-1.e-7
 out=dict(x=y,partition=(y>=t).astype(np.int64),pair_moment=w)
 b=io.BytesIO();np.savez_compressed(b,**out)
 P('relocate197_157.json').write_text(json.dumps(dict(npz_base64=base64.b64encode(b.getvalue()).decode())))
@njit
def clusters(y,w,sl,su,params,seed,iterations,LM,LU):
 t,r,p,q,c,cost,e,linear,off,nei,edge,group=params
 np.random.seed(seed)
 n=len(y);marked=np.zeros(n,np.int32)
 buf=np.zeros(100,np.int64);target=np.zeros(n);chosen=np.zeros(n,np.int32)
 cnt=0;gain=0.;D=np.zeros(len(sl));B=np.zeros(len(sl))
 nodes=np.zeros(2048,np.int64)
 for it in range(1,iterations+1):
  u=np.random.randint(n);marked[u]=it;nodes[0]=u;num=1
  count=0;val=0.;best=-.41;take=0
  heat=np.random.rand()**2*2.;pen=np.random.rand()*4
  delta=np.zeros(2048);pos=np.zeros(0)
  for st in range(28):
   idx=-1;opt=1.e10
   for i0 in range(num):
    h=nodes[i0]
    if chosen[h]==it:continue
    z=delta[i0]+heat*np.random.rand()
    if z<opt:opt=z;idx=h
   if idx<0:break
   h=idx;chosen[h]=it;buf[count]=h;count+=1
   x0=y[h];z=1. if x0<.5 else 0.;target[h]=z
   val+=(z-x0)*(linear[h]+c[h]*(z+x0))
   B[p[h]]+=r[h]*(z-x0);D[p[h]]+=r[h]*(z-x0)
   for l in range(off[h],off[h+1]):
    j=nei[l];a=edge[l]
    if chosen[j]==it:dx=(z-x0)*target[j]
    else:
     dx=z*y[j]-w[a]
     if marked[j]!=it:
      marked[j]=it;nodes[num]=j;num+=1
    val+=dx*cost[a];D[q[a]]+=dx*e[a]
   if val<best+4:
    pred=val
    for h0 in range(count):
     v=buf[h0];g0=p[v]
     if B[g0]>0:pred-=max(0.,.86*LM[g0]*B[g0]-.30*B[g0]**2)
     if B[g0]<0:pred+=max(0.,-B[g0]-sl[g0]+1.65)*(LM[g0]+.28*max(0.,-B[g0]-sl[g0]+1.65))
     if D[g0]<0:pred-=max(0.,.3*LU[g0]*(-D[g0])-.11*D[g0]**2)
     if D[g0]>0:pred+=max(0.,D[g0]-su[g0]+1.65)*(LU[g0]+.23*max(0.,D[g0]-su[g0]+1.65))
     for k0 in range(off[v],off[v+1]):
      g0=q[edge[k0]]
      if D[g0]>0:pred+=max(0.,D[g0]-su[g0]+1.65)*(LU[g0]+.23*max(0.,D[g0]-su[g0]+1.65))
    if pred>=best:continue
    ok=True
    for b in range(count):
     h=buf[b]
     if B[p[h]]+sl[p[h]]<1e-7 or su[p[h]]-D[p[h]]<1e-7:ok=False;break
     for l in range(off[h],off[h+1]):
      g=q[edge[l]]
      if su[g]-D[g]<1e-7:ok=False;break
     if not ok:break
    if ok:take=count;best=pred
   if val>12 and st>3:break
   for j0 in range(num):
    h=nodes[j0]
    if chosen[h]==it:continue
    z=1. if y[h]<.5 else 0.;dx=z-y[h]
    v=dx*(linear[h]+c[h]*(z+y[h])-LM[p[h]]*r[h])
    v+=pen*max(0.,-sl[p[h]]-B[p[h]]-dx*r[h])
    for l in range(off[h],off[h+1]):
     j=nei[l];a=edge[l];g=q[a]
     diff=dx*target[j] if chosen[j]==it else z*y[j]-w[a]
     v+=diff*cost[a]+pen*max(0.,diff*e[a]+D[g]-su[g])
    delta[j0]=v
  for b in range(count):
   h=buf[b];D[p[h]]=0.;B[p[h]]=0.
   for l in range(off[h],off[h+1]):D[q[edge[l]]]=0.
  if take:
   cnt+=1;gain+=best
   for b in range(take):
    h=buf[b];dx=target[h]-y[h]
    sl[p[h]]+=r[h]*dx;su[p[h]]-=r[h]*dx;y[h]=target[h]
    for l in range(off[h],off[h+1]):
     j=nei[l];a=edge[l];g=q[a]
     dw=y[h]*y[j]-w[a];su[g]-=dw*e[a];w[a]+=dw
 return gain,cnt

import clarabel
import scipy.sparse as sp
def solve(y,v,cut):
 n=len(y);gradient=grad(y)+2*c*y
 active=base(y)-a['low']<.2;upper=a['high']-bank(y,v)<.2
 select=((gradient*(1-2*y)<cut+active[p]*4+upper[p]*2)|((y>1.e-8)&(y<1.-1.e-8)))
 ix=np.flatnonzero(select);ids=np.cumsum(select)-1
 both=select[i]&select[j];pair=np.flatnonzero(both)
 N=len(ix);M=len(pair);K=N+M
 print('dimensions',N,M,flush=True)
 C=a['linear'].copy()
 for aa,bb in [(i,j),(j,i)]:
  take=(select[aa]&~select[bb])
  C+=np.bincount(aa[take],weights=cost[take]*y[bb[take]],minlength=n)
 Pm=sp.diags(np.r_[2*c[ix],np.zeros(M)],format='csc');lin=np.r_[C[ix],cost[pair]]
 L=np.where(y>=t,t,0.);H=np.where(y>=t,1.,t)
 u=i[both];h=j[both]
 row=[];col=[];val=[];rhs=[]
 for sgn,aa,bb in [(-1,L,L),(-1,H,H),(1,L,H),(1,H,L)]:
  idx=len(rhs)*M+np.arange(M)
  row.extend([idx]*3);col.extend([ids[u],ids[h],N+np.arange(M)])
  val.extend([-sgn*bb[h],-sgn*aa[u],np.full(M,sgn)])
  rhs.append(-sgn*aa[u]*bb[h])
 B=sp.coo_matrix((np.concatenate(val),(np.concatenate(row),np.concatenate(col))),shape=(4*M,K))
 F=sp.coo_matrix((r[ix],(p[ix],np.arange(N))),shape=(G,K)).tocsr()
 A=F+sp.coo_matrix((e[both],(q[both],N+np.arange(M))),shape=(G,K))
 for aa,bb in [(i,j),(j,i)]:
  m1=select[aa]&~select[bb]
  A+=sp.coo_matrix((e[m1]*y[bb[m1]],(q[m1],ids[aa[m1]])),shape=(G,K))
 old=np.r_[y[ix],v[both]]
 eye=sp.eye(N,K)
 Mat=sp.vstack([B,eye,-eye,A,-F],format='csc')
 R=np.r_[np.concatenate(rhs),H[ix],-L[ix],a['high']-bank(y,v)+A@old-2.e-6,base(y)-a['low']-F@old-2.e-6]
 keep=np.r_[np.ones(4*M+2*N,bool),np.diff(A.indptr)>0,np.diff(F.indptr)>0]
 Mat=Mat[keep].tocsc();R=R[keep];
 cfg=clarabel.DefaultSettings();cfg.verbose=False;cfg.max_threads=1;cfg.time_limit=12.;cfg.max_iter=65
 sol=clarabel.DefaultSolver(Pm,lin,Mat,R,[clarabel.NonnegativeConeT(len(R))],cfg).solve()
 print(sol.status,sol.solve_time,flush=True)
 dual=np.zeros(len(keep));dual[keep]=sol.z
 global LM,LU
 LM=dual[-G:];LU=dual[-2*G:-G]
 if str(sol.status) not in ('Solved','AlmostSolved'):return y,v
 X=np.array(sol.x);ynew=y.copy();ynew[ix]=X[:N];wnew=vals(ynew);wnew[both]=X[N:]
 test(ynew,wnew)
 if obj(ynew,wnew)<-73551.04 and (base(ynew)>=a['low']-1.e-7).all() and (bank(ynew,wnew)<=a['high']+1.e-7).all():
  z=(y>=t).astype('i8')
  out=dict(x=ynew,partition=z,pair_moment=wnew)
  b=io.BytesIO();np.savez_compressed(b,**out)
  P('opt197_157_'+str(round(-obj(ynew,wnew)*1000))+'.json').write_text(json.dumps(dict(npz_base64=base64.b64encode(b.getvalue()).decode())))
 return ynew,wnew
init=dict(np.load(io.BytesIO(base64.b64decode(json.loads(P('relocate197_157.json').read_bytes())['npz_base64']))))
params=t,r,p,q,c,cost,e,a['linear'],off,nei,edge,np.argsort(p).reshape(-1,32)
y=init['x'].copy();w=vals(y);solve(y,w,1.)
for sd in range(1):
 sl=base(y)-a['low']+1.65;su=a['high']-bank(y,w)+1.65
 g,num=clusters(y,w,sl,su,params,243+sd,59000,LM.copy(),LU.copy())
 print('clusters',num,g,flush=True)
 test(y,w)
 X,Z=solve(y,w,2.1)
 if obj(X,Z)<-73555.51:break

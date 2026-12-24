"""Integer 2-club pricing via a bounded-width local projection.
Project each legal column onto the densest subset contained in five consecutive
spanning-cycle positions. For every omitted vertex j, charge -p[j] to the
column and allow the matching local singleton stub at +p[j]. Actual partitions
always lift to equal-cost integral tilings. Dropping stub consistency can only
lower the optimum. No synthetic columns are used as primal solutions.
"""
import os,sys,time,hashlib,json
from pathlib import Path as P
for name in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMBA_NUM_THREADS'):os.environ[name]='1'
import numpy as np
from numba import njit
path=P(__file__).resolve().parent
sys.path.insert(0,str(path.parents[2]/'src'/'hard'))
import club198 as model
def getdata():
 src=path/'instance.json';arr=path/'data.npz'
 assert hashlib.sha256(src.read_bytes()).hexdigest()=='5c747bee14b42820d9cb6756ee4d93c48c0fb76706d795301d5bae34d944d57c'
 assert hashlib.sha256(arr.read_bytes()).hexdigest()=='e608106f730b63ed327d1e974a550ab9aaf273260d067dfb5c982a9b873d7d61'
 d=json.loads(src.read_bytes());a=dict(np.load(arr,allow_pickle=False))
 n=d['vertices'];e=a['edges'];assert n==1000019 and d['s']==2
 prev=np.roll(e[:n],1,axis=0);u=np.where((e[:n,0]==prev[:,0])|(e[:n,0]==prev[:,1]),e[:n,0],e[:n,1])
 assert np.array_equal(np.sort(u),np.arange(n))
 inv=np.empty_like(u);inv[u]=np.arange(n)
 return d,a,u,inv
@njit
def projection(rows,anchor,mask,out,h):
 for row in rows:
  m=len(row);width=1;lo=0;hi=0
  for i in range(m):
   for j in range(i+width,m):
    if row[j]-row[i]>4:break
    width=j-i+1;lo=i;hi=j
  z=row[lo];anchor[h]=z;v=0
  for i in range(lo,hi+1):v|=1<<(row[i]-z)
  mask[h]=v
  if width==m:out[h]=-1
  elif width==m-1:out[h]=row[0] if lo else row[m-1]
  else:out[h]=-2
  h+=1
 return h
@njit
def scatter(n,x,y,z):
 ptr=np.zeros(n+1,np.int32)
 for i in x:ptr[i+1]+=1
 for i in range(n):ptr[i+1]+=ptr[i]
 b=ptr.copy()
 mask=np.empty_like(y);leaf=np.empty_like(z)
 for k in range(len(x)):
  h=b[x[k]];b[x[k]]+=1;mask[h]=y[k];leaf[h]=z[k]
 return ptr,mask,leaf
def generate(d,a,inv):
 n=len(inv);N=8*n
 X=np.empty(N,'i4');M=np.empty(N,'u1');F=np.empty(N,'i4')
 free=np.zeros(n,np.bool_);h=0;count=np.zeros(11,np.int64)
 for block in model.catalog(d,a):
  assert h+len(block)<=N
  row=np.sort(inv[block],axis=1);count[row.shape[1]]+=len(row)
  k=projection(row,X,M,F,h);exc=F[h:k]==-2
  if exc.any():free[row[exc].ravel()]=True
  h=k
 print('catalog',h,count,'exceptions',np.sum(F[:h]==-2),'freed',free.sum(),flush=True)
 ptr,mask,leaf=scatter(n,X[:h],M[:h],F[:h])
 offer=np.zeros(n,np.bool_);offer[leaf[leaf>=0]]=True
 return ptr,mask,leaf,offer,free
@njit
def solve_dp(ptr,mask,leaf,offer,free,p,S):
 n=len(p);f=np.zeros(16,np.int64);g=f.copy();rec=np.zeros((n,8),np.int32)
 best=np.empty(16,np.int64);opt=np.empty(16,np.int32);which=opt.copy()
 for i in range(n-1,-1,-1):
  for j in range(8):g[2*j+1]=f[j];g[2*j]=10**16
  tot=0
  for j in range(16):best[j]=10**16
  for k in range(ptr[i],ptr[i+1]):
   w=mask[k]>>1;t=leaf[k]
   if t==-2:continue
   v=S if t==-1 else S-p[t]
   if best[w]==10**16:which[tot]=w;tot+=1
   if v<best[w]:best[w]=v;opt[w]=k
  if offer[i] and p[i]<best[0]:best[0]=p[i];opt[0]=-1
  if free[i] and 0<best[0]:best[0]=0;opt[0]=-2
  for z in range(tot):
   w=which[z];charge=best[w]
   for j in range(8):
    if w&j:continue
    v=charge+f[w|j]
    if v<g[2*j]:g[2*j]=v;rec[i,j]=opt[w]
  f,g=g,f
 dx=np.zeros(n,np.int16);cur=0
 for i in range(n):
  if cur&1:cur>>=1;continue
  k=rec[i,cur>>1]
  if k<0:
   if k==-1:dx[i]+=1
  else:
   cur|=mask[k];t=leaf[k]
   if t>=0:dx[t]-=1
  cur>>=1
 return f[0],dx
def initial():
 t=time.time()
 d,a,u,inv=getdata();built=generate(d,a,inv);print('generated',time.time()-t,flush=True)
 np.savez('graph159.npz',ptr=built[0],mask=built[1],leaf=built[2],offer=built[3],free=built[4],u=u)
 return (*built,u)
def get():
 if not P('graph159.npz').exists():return initial()
 return tuple(dict(np.load('graph159.npz')).values())
S=10**7
def check(file):
 d,a,u,inv=getdata();built=generate(d,a,inv)
 p=np.load(file)['p'];assert p.dtype==np.int64 and p.shape==(len(u),)and np.max(np.abs(p))<4*S
 lb,dx=solve_dp(*built,p,S)
 print('verified',lb,'ceiling',-(-lb//S),flush=True)
if __name__=='__main__':
 if len(sys.argv)>1:check(sys.argv[1])
 else:
  *built,u=get()
  for p in [np.full(len(u),S//4,np.int64),np.rint(-np.load('cert23.npz')['multipliers'][u]*S).astype(np.int64)]:
   start=time.time();v,dx=solve_dp(*built,p,S)
   print(v/S,np.count_nonzero(dx),dx.min(),dx.max(),time.time()-start,flush=True)

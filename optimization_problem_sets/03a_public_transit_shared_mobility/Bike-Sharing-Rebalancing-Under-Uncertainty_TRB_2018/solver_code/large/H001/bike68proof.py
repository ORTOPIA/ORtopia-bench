from common import *
from numba import njit
import bike68 as mod
pid='P0068';d,a=load(pid);q=a['q'];w=a['probability']
S,N=q.shape;L=1<<N;T=d['truck']
assert q.dtype.kind=='i' and np.abs(q).max()<=T and (w>0).all()
C=a['cost'];cmin=C[C>0].min()
def den(v):return max(float(x).as_integer_ratio()[1]for x in np.ravel(v))
Q=den(w)
weights=np.array([int(F(u)*Q)for u in w],dtype=object)
rate=F(str(d['epsilon']))*F(float(cmin))
scale=den(C)*Q*4
assert (rate*scale/Q).denominator==1
D=np.array([[int(F(v)*scale)for v in row]for row in C],dtype=object)
@njit
def penalty(q,w,T):
 y=np.empty(L,np.int64);tmp=np.zeros(L,np.int16);y[:]=0
 for s in range(S):
  for i in range(N):
   z=1<<i
   for j in range(z):
    t=tmp[j]+q[s,i];tmp[z+j]=t
    y[z+j]+=max(0,abs(t)-T)*w[s]
 return y
if __name__=='__main__':
 K=1<<42;low=np.floor(w*K).astype('i8')
 assert (rate*scale/K).denominator==1
 Z=penalty(q,low,T)
 print('initial',Q,scale,rate,flush=True)
 rev=[{}for _ in range(L)]
 direct=[0]*L;ans=[0]*L;pick=[0]*L;gap=[0]*L
 for b in range(1,L):
  ids=[i+1 for i in range(N)if (b>>i)&1]
  row=rev[b]
  for i in ids:
   v=b^(1<<(i-1));row[i]=min((x+D[h,i] for h,x in rev[v].items()),default=D[0,i])
  travel=min(x+D[h,0]for h,x in row.items())
  if len(ids)<=2:
   dev=np.maximum(0,abs(q[:,np.array(ids)-1].sum(axis=1))-T)
   loss=int(dev@weights)*int(rate*scale/Q)
  else:loss=int(Z[b])*int(rate*scale/K)
  direct[b]=travel+loss
  left=b&(b-1);u=left;best=None;winner=0
  while True:
   k=b^u;tot=ans[u]+direct[k]
   if best is None or best>tot:best=tot;winner=k
   if u==0:break
   u=(u-1)&left
  ans[b]=best;pick[b]=winner
 b=L-1;routes=[]
 while b:
  k=pick[b];routes.append([i+1 for i in range(N)if(k>>i)&1]);b^=k
 print('best',float(F(ans[-1],scale)),routes,'max subset',max(map(len,routes)))
 if max(map(len,routes))>2:sys.exit()
 src,dst=np.nonzero(C>0);E=len(src);chosen=np.zeros(E,bool);flow=np.zeros((S,E),np.int32);minus=np.zeros((S,N),np.int32);plus=minus.copy()
 for route in routes:
  l=route[0];h=route[-1]
  if D[0,h]+D[h,l]+D[l,0]<D[0,l]+D[l,h]+D[h,0]:route.reverse()
  load=np.maximum(0,-np.minimum.accumulate(q[:,np.array(route)-1].cumsum(1),axis=1)[:,-1]).clip(0,T)
  for i,j in zip([0]+route,route+[0]):
   e=np.flatnonzero((src==i)&(dst==j))[0];chosen[e]=True;flow[:,e]=load
   if j:
    t=load+q[:,j-1];load=t.clip(0,T)
    minus[:,j-1]=np.maximum(-t,0);plus[:,j-1]=np.maximum(t-T,0)
 sol=dict(route=chosen,flow=flow,minus=minus,plus=plus)
 report=mod.verify(d,a,sol);assert report['passed']
 xt=sum(D[i,j] for i,j in zip(src[chosen],dst[chosen]))+int((minus+plus).sum(1)@weights)*int(rate*scale/Q)
 assert xt==ans[-1]
 f=OUT/'bike68sol.npz';np.savez_compressed(f,**sol)
 log(pid,xt/scale,xt/scale,True,'全站点子集最短环加逐情景库存误差下界的精确集合划分','全部最优子路线只有一站或两站，符号异同分类装载达到误差下界。',exact_value=str(F(xt,scale)),routes=routes,solution_sha256=sha(f.read_bytes()),verification=report)

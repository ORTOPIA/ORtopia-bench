from basis159 import *
from delivery145 import verify
def decode(src='air145.npz'):
 f=root/'theory158'/src if isinstance(src,str)else src
 z=np.load(f)['decisions']
 V=N+2
 u,v=np.nonzero(np.arange(N+1)[:,None]!=np.arange(1,N+2)[None,:]);v+=1
 E=len(u);F=len(a['launch']);stride=2*E+F+2*N+1
 triples=list(zip(a['launch'].tolist(),a['delivery'].tolist(),a['recover'].tolist()))
 lookup={t:i for i,t in enumerate(triples)}
 ids=np.zeros((V,V),np.int32);ids[u,v]=np.arange(E)
 paths=[];modes=[];seq=[]
 for k in range(K):
  b=z[k*stride:(k+1)*stride];h=np.flatnonzero(b[:E]>.5)
  nxt=dict(zip(u[h],v[h]));flight={}
  for f in np.flatnonzero(b[2*E:2*E+F]>.5):
   i,j,t=triples[f];flight[i]=(j,t)
  p=[0]
  while p[-1] in nxt:p.append(nxt.pop(p[-1]))
  assert p[-1]==V-1 and not nxt
  paths.append(np.array(p));modes.append(flight)
 clock=z[K*stride:K*stride+V]
 late=z[-2*N:-N];reject=z[-N:]
 def pad(k):return np.r_[0,a[k],0]
 demand,due,fee,pen=map(pad,['demand','deadline','late_price','rejection'])
 road=a['truck_time'];fly=a['air_time']
 return locals()

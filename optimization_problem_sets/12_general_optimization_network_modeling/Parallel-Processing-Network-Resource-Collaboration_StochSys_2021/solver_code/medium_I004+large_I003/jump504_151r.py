import json,math
from pathlib import Path
import numpy as np
from numba import njit
def data(t):
 d=json.loads(Path('inputs31/P0504-'+t+'/instance.json').read_bytes())
 p=d['base_instance']['parameters'];r=p['system_index'];mu=2.
 h=np.asarray(p['holding_cost'])*d['holding_multipliers']
 lam=np.array([v['a']+v['c']/r for v in p['arrival_rate_family']])
 atom,=p['initial_queue_law']['atoms']
 q=np.floor(np.array(atom['limit'])*r).astype(np.int64)+atom['offset']
 delta=p['discount_rate'];eta=delta/r**2;div=r*delta*d['physical_clock_multiplier']
 cols=[set(np.flatnonzero(v)) for v in np.array(p['incidence']).T]
 children=[[j for j,y in enumerate(cols) if y<x and not any(y<z<x for z in cols)]for x in cols]
 child=np.array([c or [-1,-1] for c in children])
 return h, lam, q, child, eta, div
from net504_149_upper import occupancy
import math,time
@njit
def seven(a,c,z,eta,dims,init,passes):
 strides=np.ones(7,dtype=np.int64)
 for r in range(6,0,-1):strides[r-1]=strides[r]*(dims[r]+1)
 v=np.zeros(strides[0]*(dims[0]+1))
 old=0.;idx=0
 for r in range(7):idx+=strides[r]*init[r]
 for rep in range(passes):
  k=-1
  for u in range(dims[0]+1):
   for s in range(dims[1]+1):
    for p in range(dims[2]+1):
     for x in range(dims[3]+1):
      for y in range(dims[4]+1):
       for i in range(dims[5]+1):
        for j in range(dims[6]+1):
         k+=1
         state=(u,s,p,x,y,i,j)
         t=0.;den=eta;self=v[k]
         for r in range(7):
          if state[r]<dims[r]:
           t+=a[r]*v[k+strides[r]]
           den+=a[r]
         if u and not ((s or (x and y)) and (p or (i and j))):
          t+=2.*(v[k-strides[0]] if u<dims[0] else min(self,v[k-strides[0]]));den+=2.
         else:
          t+=2.*c[0]*z[0,u]
          if s and not(x and y):
           t+=2.*(v[k-strides[1]] if s<dims[1] else min(self,v[k-strides[1]]));den+=2.
          else:
           t+=2.*c[1]*z[1,u+s]
           if x:t+=2.*min(self,v[k-strides[3]]);den+=2.
           if y:t+=2.*min(self,v[k-strides[4]]);den+=2.
          if p and not(i and j):
           t+=2.*(v[k-strides[2]] if p<dims[2] else min(self,v[k-strides[2]]));den+=2.
          else:
           t+=2.*c[2]*z[2,u+p]
           if i:t+=2.*min(self,v[k-strides[5]]);den+=2.
           if j:t+=2.*min(self,v[k-strides[6]]);den+=2.
         v[k]=t/den
  ans=v[idx]
  if rep%12==11:
   if rep>80 and ans-old<1.e-10:break
   old=ans
 return ans,rep+1
def top(tier,dims,passes):
 h,lam,q,ch,eta,div=data(tier)
 left,right=ch[0]
 ids=[0,left,right,*ch[left],*ch[right]]
 a=lam[ids];mu=2.
 c=np.array([h[ch[i]].sum()-h[i]for i in ids[:3]])
 init=np.minimum(dims,q[ids])
 w=a[0]+np.r_[0.,a[1:3]]+2.+eta
 b=4./(w+np.sqrt(w*w-8.*(w-2.-eta)))
 z=1.-b[:,None]**np.arange(sum(dims)+1)
 t=time.time();gain,it=seven(a,c,z,eta,np.array(dims),init,passes)
 print(tier,gain/div,it,time.time()-t,flush=True)
 return gain/div

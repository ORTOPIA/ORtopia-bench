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
import jump504_151b as jf
import jump504_151r as jr
import jump504_151c as jc
from net504_149_upper import occupancy
def baseline(t):
 h,lam,q,ch,eta,div=data(t)
 par={k:i for i,pair in enumerate(ch)for k in pair if k>=0}
 path=[];base=0.
 for i,(x,y) in enumerate(ch):
  anc=path[par[i]] if i else []
  path.append(anc+[i])
  def val(ids):return occupancy(lam[ids].sum(),2.,eta,int(q[ids].sum()))
  base+=h[i]*(val(anc+[i])-val(anc))
 return base/div
def rg():
 h,lam,q,ch,eta,div=data('large')
 x,y=ch[0];ids=[0,x,y]
 a=np.r_[0.,lam[ids]]
 init=(0,*q[ids])
 w=lam[0]+2.+eta
 b=4./(w+math.sqrt(w*w-8.*lam[0]))
 z=1.-b**np.arange(120)
 c=h[x]+h[y]-h[0]
 v,it=jf.fork(a,eta,c,z,init,(1,48,48,48),1700)
 return v/div
def bound(tier,cached=False):
 d=json.loads(Path('inputs31/P0504-'+tier+'/instance.json').read_bytes())
 p=d['base_instance']['parameters']
 assert all(law==dict(kind='exponential',mean=.5)for law in p['service_laws'])
 assert all(law==dict(kind='exponential',mean=1)for law in p['base_interarrival_laws'])
 assert all(v['b']==0 for v in p['arrival_rate_family'])
 assert p['initial_queue_law']['atoms'][0]['probability']==1
 h,lam,q,ch,eta,div=data(tier)
 cols=[set(np.flatnonzero(v)) for v in np.array(p['incidence']).T]
 for i,(x,y)in enumerate(ch):
  if x<0:assert len(cols[i])==1
  else:
   assert x>i and y>i and cols[x].isdisjoint(cols[y]) and cols[x]|cols[y]==cols[i]
   assert h[x]+h[y]>h[i]
 assert sorted(ch[ch>=0].tolist())==list(range(1,len(h)))
 prev=baseline(tier)
 if tier=='medium':
  assert list(ch[0])==[1,6] and set(i for i,p in enumerate(ch) if p[0]>=0)=={0,1,3,6,7,10}
  dims=(15,11,11,6,6,6,6)
  top=jr.top(tier,dims,700) if not cached else 1.2608538461604526
  base,gs=jf.eval0(tier,15,800)
  assert abs(base-prev)<1.e-7
  val=[top]+gs
 else:
  assert list(ch[0])==[1,16] and list(ch[1])==[2,9] and list(ch[16])==[17,24]
  assert np.array_equal(h[1:16],h[16:])and np.array_equal(lam[1:16],lam[16:])and np.array_equal(q[1:16],q[16:])
  assert np.array_equal(np.where(ch[1:16]<0,-1,ch[1:16]+15),ch[16:])
  for n in (2,9,17,24):
   assert all(ch[k][0]<0 for m in ch[n] for k in ch[m])
  dims=(10,6,6,4,4,4,4,23)
  top=rg()
  gs=[jc.mid('large',n,dims,850) if not cached else json.loads(Path(f'jump504_151mid_{n}.json').read_bytes())for n in (2,9)]
  val=[top]+gs+gs
 upper=prev-sum(val)+1.e-5
 z=dict(tier=tier,upper_bound=upper,ancestor_priority=prev,credits=val,dims=dims,padding=1.e-5,formal_interval_arithmetic=False)
 Path('jump504_151upper_'+tier+'.json').write_text(json.dumps(z))
 print(z,flush=True)
 return z
if __name__=='__main__':
 import sys
 bound(sys.argv[1])

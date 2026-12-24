import numpy as np,json,hashlib,time,sys,math
from pathlib import Path
from numba import njit
W=Path(__file__).resolve().parent
p=W if (W/'instance.json').exists() else W.parents[1]/'inputs31/P0174-real'
assert hashlib.sha256((p/'instance.json').read_bytes()).hexdigest()=='50e4357abf028a2da6dadd058fe1b9f177b9ebd0bf071f35b89dab7526996a9a'
assert hashlib.sha256((p/'wave.txt').read_bytes()).hexdigest()=='e0fa64a699de0435a414be5e61defcd941a7731d0ae056147f576c8b3ee2f948'
d=json.loads((p/'instance.json').read_bytes())
def parse(d,base):
 ss=d["shelves"];U=len(d['products']);S=len(ss)
 idx={s:i+1 for i,s in enumerate(ss)};idx[d["start"]]=0;idx[d["end"]]=S+1
 D=np.full((S+2,S+2),-1,np.int64)
 for line in (base/'wave.txt').read_text(encoding='latin1').split('//LocStart LocEnd ShortestPath')[1].split('//Location coordinates')[0].splitlines():
  if line.strip():
   u,v,dd=map(int,line.split())
   if u in idx and v in idx:D[idx[u],idx[v]]=dd
 assert np.all(D[np.triu_indices(S+2,1)]>=0)
 sku=np.array([idx[d['products'][str(i+1)][0]] for i in range(U)])
 dem=np.zeros((len(d['orders']),U),np.int64)
 for i,u in d['orders'].items():
  for j,v in u['lines'].items():dem[int(i)-1,int(j)-1]=v
 attrs=dem@np.array([d['products'][str(i+1)][1:] for i in range(U)])
 return D,sku,dem,attrs
D,sku,dem,attr=parse(d,p)
cap=np.array(d['robot_capacity']);R=d['robots'];P=d['pickers'];H=d['handling_ticks_per_positive_sku'];S=len(d['shelves']);N,U=dem.shape
pool=np.argsort(-dem,axis=1)
nn=(dem>0).sum(1)
ini=json.loads((p/'prior_solution.json').read_bytes())if (p/'prior_solution.json').exists()else {}
def seed(g):
 ids=np.full(N,-1,np.int64)
 for i,b in enumerate(g):ids[np.array(b,dtype=int)-1]=i
 assert ids.min()>=0
 return ids
if __name__=='__main__':
 g=seed(ini['batches']);res=[]
 for i in range(R):
  l=np.where(g==i)[0];q=dem[l].sum(0)>0;rs=np.r_[0,np.unique(sku[q]),S+1];res.append([i,len(l),q.sum(),int(D[rs[:-1],rs[1:]].sum()),ini['robot_end'][i]])
 print('used',np.sum(nn),D[0,-1],np.array(res))
 print('D',D[:6,:15]);print('max',D.max(),'nontrivial',np.unique(D[0,1:-1]+D[1:-1,-1])[:50])
 print('SKU operations',np.sum(res,axis=0),'max count',np.bincount(sku).max())
 print((dem.sum(0)==0).sum(),len(set(sku)),max(nn));print('cap',attr.sum(0)/cap)
 print('picker route lengths',list(map(len,ini['pickers_routes'])))

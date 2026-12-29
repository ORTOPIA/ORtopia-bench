import json,sys,subprocess,tempfile,hashlib
from collections import defaultdict
from pathlib import Path
import numpy as np
def loadx(extra=0):
 x=json.loads(source.read_bytes())
 D=np.array(x['distances_metres'])//100;T=np.array(x['travel_seconds']);L=len(T);o=x['orders']
 assert np.all(D*100==x['distances_metres'])and np.all(D>=0)and np.all(T>=0)
 assert x['setup']==180 and x['epoch']==600 and all(k['release']<=600 and k['load']==k['unload']==k['quarters']*60 for k in o)
 K=[19,20,29,53,57,62,83,134,79,21,150,143,152]
 G=defaultdict(list);AB=[];C=[];d=[]
 for j,h in enumerate(o):
  y,z=K.index(h['pickup']),K.index(h['delivery'])
  row=(y,z,h['quarters'],h['due']+2-600,j+1)
  if y<8 and z<8:G[y,z].append(row)
  elif z==11:d.append(row)
  elif y==12:C.append(row)
  else:AB.append(row)
 assert len(d)==1 and all(i[1]<8 for i in C+AB)
 U=[];more=[]
 for g in G.values():
  g.sort(key=lambda x:-x[2]);U.append(g[0]);more+=g[1:]
 more.sort(key=lambda x:([13,29,28,2].index(x[-1]) if x[-1]in[13,29,28,2]else 10));U+=more[:extra]
 print('atoms',U,'D',d,'remote',AB,C,flush=True)
 dist=np.array([D[i]for i in K]);travel=np.array([T[i]for i in K])+180
 for v,i in enumerate(K):dist[v,i]=0;travel[v,i]=0
 # Pareto frontier by allowable hop count, then by distance.
 assert np.all((12*D-1<=T)&(T<=12*D+1))
 seq=[dist.copy()];tt=[travel.copy()]
 for k in range(2,L+1):
  cand=seq[-1][:,:,None]+D[None,:,:]
  a=cand.min(axis=1)
  b=np.where(cand==a[:,None,:],tt[-1][:,:,None]+T[None,:,:]+180,10**9).min(axis=1)
  b=np.minimum(b,np.where(seq[-1]==a,tt[-1],10**9))
  if np.all(a==seq[-1])and np.all(b==tt[-1]):break
  seq.append(a);tt.append(b)
 # For a fixed hop count, a longer path may be faster; independently minimize both.
 costs=seq;tm=[travel.copy()]
 for j in range(1,len(costs)):
  tm.append(np.minimum(tm[-1],(tm[-1][:,:,None]+T[None,:,:]+180).min(axis=1)))
 with inp.open('w') as f:
  rows=U+d+AB+C;print(len(U),len(rows),file=f)
  for v in rows:print(*v,file=f)
  for i in range(len(K)):
   for j in K:
    # shortest path with <=h hops may use fewer hops. time lower bound for exactly h hops.
    z=[];prev=10**9
    for h in range(len(costs)):
     a=int(costs[h][i,j])
     if a>=prev:continue
     prev=a
     z.append((a,0 if j==K[i] else 12*a+(h+1)*179))
    print(len(z),*[y for v in z for y in v],file=f)
 print('edges',len(seq))

if __name__=='__main__':
 source=Path(sys.argv[1])
 if hashlib.sha256(source.read_bytes()).hexdigest()!='04cfc1b30c9520d5a21b9f39716b15dd51a6c9043b27ada075865c11cf62de57':
  raise ValueError('This relaxation is specialized to P0278 real')
 with tempfile.TemporaryDirectory() as work:
  inp=Path(work)/'input.txt'
  loadx(2)
  exe=Path(work)/'dp'
  subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('nest278.cpp')),'-o',str(exe)],check=True)
  with inp.open() as stream:
   subprocess.run([str(exe)],stdin=stream,check=True)

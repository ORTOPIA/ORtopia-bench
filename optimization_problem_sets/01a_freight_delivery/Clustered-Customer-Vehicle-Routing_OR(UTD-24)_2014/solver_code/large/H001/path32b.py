"""P0048. Enumerate elementary near-zero reduced-cost tours using complete reverse
capacity pricing. Restricted master used only for feasible routing solutions."""
from pathlib import Path
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options detected:.*threads.*")
import json,math,time,os
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy import sparse
from numba import njit
from path31 import network,dp31,encode,INF,SCALE

@njit
def pool32(g,load,Q,dep,end,C,p,s,lb,threshold,start,steps,limit):
 N=len(g)
 visits=np.zeros(len(load),np.uint8)
 stops=np.zeros(Q+2,np.int64)
 pos=np.zeros(Q+2,np.int64)
 rem=np.full(Q+2,Q,np.int64);prices=np.zeros(Q+2,np.int64)
 total=np.zeros(Q+2,np.int64)
 pos[0]=start;level=0;count=0;scans=0
 maxsize=Q//load.min()
 rows=np.full((limit,maxsize+1),-1,np.int64)
 while count<limit and scans<steps:
  if pos[level]>=N or rem[level]<1:
   if level==0:break
   level-=1
   visits[g[stops[level]]]=0
   continue
  v=pos[level];pos[level]+=1
  h=g[v];w=load[h]
  if visits[h] or w>rem[level]:continue
  d=dep[v] if not level else C[v,stops[level-1]]
  if d>=INF:continue
  # lb[q,v] already includes the price at v and the depot return 
  if prices[level]+d+lb[rem[level],v]>s+threshold:continue
  prices[level+1]=prices[level]+d-p[h]
  total[level+1]=total[level]+d
  stops[level]=v
  if prices[level+1]+end[v]<=s+threshold and (threshold<0 or level==0 or g[stops[0]]<h):
   rows[count,0]=total[level+1]+end[v]
   for k in range(level+1):rows[count,k+1]=stops[k]
   count+=1
   if count==limit:break
  pos[level+1]=0;rem[level+1]=rem[level]-w
  visits[h]=1;level+=1;scans+=1
 return rows[:count],pos[0],scans

def problem(d,a):
 Q,g,load,dep,end,C,p0,K=network('P0048-large',d,a)
 N=len(load);nodes=[np.flatnonzero(g==i).tolist()for i in range(N)]
 xy=a['xy'];depot=a['depot']
 def decode(routes):
  source=[];target=[];entries=[];exits=[];value=0.
  assert len(routes)==K
  assert sorted(int(g[v])for row in routes for v in row)==list(range(N))
  for row in routes:
   assert sum(load[g[v]]for v in row)<=Q
   prev=len(g)
   for v in row:
    z=nodes[g[v]]
    best=math.inf
    for u in z:
     if u==v:continue
     path=xy[[u,*[w for w in z if w!=u and w!=v],v]]
     leg=float(np.linalg.norm(path[0]-(depot if prev==len(g)else xy[prev]))+np.linalg.norm(np.diff(path,axis=0),axis=1).sum())
     if leg<best:best=leg;start=u
    source.append(prev);target.append(start);entries.append(start);exits.append(v)
    prev=v;value+=best
   source.append(prev);target.append(len(g));value+=float(np.linalg.norm(xy[prev]-depot))
  return value,dict(source=np.array(source),target=np.array(target),entry=np.array(entries),exit=np.array(exits))
 return Q,g,load,dep,end,C,K,N,decode

def solve(n,d,a,out,deadline):
 assert n=='P0048-large'
 now=time.time()
 Q,g,load,dep,end,C,K,N,decode=problem(d,a)
 R=Path(__file__).resolve().parent
 files=list((R.parent/'runs').glob(n+'_*/route31.json'))+[R/'inputs31'/n/'route31.json',R/'localpriceP0048-large.json']
 prices=max((json.loads(f.read_bytes())for f in files if f.exists()),key=lambda c:c['lower_numerator'])
 assert prices['problem']==n and prices['Q']==Q and prices['scale']==SCALE
 p=np.asarray(prices['prices'],dtype=np.int64);s=prices['fixed']
 rev=C.T.copy()
 x,_=dp31(Q,g,load,end,rev,np.argsort(rev,axis=1).astype(np.int32),p)
 lb=np.minimum.accumulate(x[:,:,0],axis=0)
 # Standard dual recertification using the full, non-elementary route minimum.
 lower=(int(p.sum())+K*int((lb[-1]+dep).min())-1)/SCALE
 print('recomputed bound',lower,flush=True)
 cols={};solution=None;objective=math.inf
 def ingest(rows):
  for row in rows:
   seq=row[1:];seq=seq[seq>=0]
   key=tuple(sorted(g[seq].tolist()))
   v=int(row[0])
   if key not in cols or v<cols[key][0]:cols[key]=(v,seq.tolist())
 def lift(threshold):
  nonlocal p,s,lower,lb
  idx=np.fromiter((i for key in cols for i in (*key,N)),dtype='i4')
  ptr=np.r_[0,np.cumsum([len(key)+1 for key in cols])]
  mat=sparse.csr_matrix((np.ones(len(idx)),idx,ptr),shape=(len(cols),N+1))
  rc=np.array([v[0]for v in cols.values()])-mat@np.r_[p,s]
  # For all omitted routes the reduced cost is above threshold. Price
  # increments are bounded by load_i*h, and the vehicle price change by
  # threshold-Q*h, h >= 0. Then every omitted route is still covered.
  # Embed a positive per-vehicle move independent of h using a free u.
  A=sparse.vstack([sparse.hstack([mat,sparse.csr_matrix((len(cols),1))]),sparse.hstack([sparse.eye(N+1),sparse.csr_matrix(np.r_[-load,Q][:,None])])])
  b=np.r_[rc,np.zeros(N),threshold]
  res=linprog(-np.r_[np.ones(N),K,0],A_ub=A,b_ub=b/SCALE,bounds=[(-13.,13.)]*(N+1)+[(0,.8)],method='highs-ds',options={'threads':1,'time_limit':20.})
  if not res.success:return False
  di=np.floor(res.x[:-1]*SCALE).astype(np.int64)
  # Repair residuals on all enumerated routes and the omitted set exactly.
  h=max(0.,res.x[-1]*SCALE)
  # Max possible omitted sum bounded by 0/1 knapsack over cluster loads.
  val=np.zeros(Q+1,np.int64)
  for j,w in enumerate(load):
   if di[j]>0:val[w:]=np.maximum(val[w:],val[:-w]+di[j])
  di[-1]-=max(0,int(np.max(mat@di-rc)),int(val[-1])+int(di[-1])-threshold)
  newp=p+di[:-1];news=s+int(di[-1])
  trial=(int(newp.sum())+K*news-1)/SCALE
  if trial<lower-1:return False
  # Separate global certificate, independent of LP residual correction:
  # any strictly negative route in integer units has reduced cost <= -1.
  # Reverse q-route labels are optimistic lower bounds for the unvisited
  # suffix. Explore all remaining elementary extensions, in BOTH directions.
  assert max(abs(newp))<10**10 and abs(news)<10**10
  x,_=dp31(Q,g,load,end,rev,order,newp)
  newlb=np.minimum.accumulate(x[:,:,0],axis=0)
  negative,stop,scans=pool32(g,load,Q,dep,end,C,newp,news,newlb,-1,0,2500000,1)
  if len(negative)or stop!=len(g)or scans>=2500000:
   print('rejected provisional prices',len(negative),stop,scans,flush=True);return False
  p=newp;s=news;lb=newlb
  if trial>lower:
   lower=trial
   record=dict(lower=trial,prices=p.tolist(),fleet_price=s,scale=SCALE,states=scans,
               all_start_endpoints=stop,negative_elementary_routes=0,capacity=Q,vehicles=K)
   tmp=out/'positive32.tmp';tmp.write_text(json.dumps(record));tmp.replace(out/'certified32.json')
  print('certified elementary price',trial,'seconds',round(time.time()-now,2),flush=True)
  return True
 def master(limit):
  nonlocal solution,objective
  M=len(cols);index=np.fromiter((i for key in cols for i in (*key,N)),dtype='i4')
  ptr=np.r_[0,np.cumsum([len(key)+1 for key in cols])]
  mat=sparse.csc_matrix((np.ones(len(index)),index,ptr),shape=(N+1,M))
  rhs=np.r_[np.ones(N),K]
  c=np.array([v[0]for v in cols.values()])/SCALE
  # Remove the dual point exactly on all full covers to improve conditioning.
  c-=mat.T@np.r_[p,s]/SCALE
  res=milp(c,integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(mat,rhs,rhs),options={'threads':1,'time_limit':max(1.,limit),'mip_rel_gap':.0001})
  print('MILP',M,res.status,res.fun,'time',round(time.time()-now,2),flush=True)
  if res.x is None:return
  use=np.flatnonzero(res.x>.5)
  if len(use)!=K or not np.all(mat[:,use].sum(axis=1).A1==rhs):return
  values=list(cols.values())
  value,sol=decode([values[i][1]for i in use])
  assert value>=lower
  if value<objective:
   objective=value;solution=sol
   temp=out/'path32_stage.npz';np.savez_compressed(temp,**sol)
   temp.replace(out/'path32_feasible.npz')
   print('feasible',value,'width',(value-lower)*100/value,flush=True)
 order=np.argsort(rev,axis=1).astype(np.int32)
 for step,tau in enumerate([.1,.22,.32,.46,.55,.6,.62,.65,.7,.76,.82,.87,.95,1.,1.1,1.2]):
  if time.time()>deadline-15:break
  rows,stop,scans=pool32(g,load,Q,dep,end,C,p,s,lb,round(tau*SCALE),0,3000000,300000)
  ingest(rows)
  print('pool',tau,stop,scans,len(rows),len(cols),round(time.time()-now,2),flush=True)
  if time.time()>deadline-10:break
  if stop==len(g) and len(rows)<300000 and scans<3000000:lift(round(tau*SCALE))
  if len(cols)>K and step>=8:
   limit=min(9. if tau<.6 else (20. if tau<1. else 70.),deadline-time.time()-10)
   if limit>1:master(limit)
  if objective<=lower/.998 or len(cols)>80000:break
 z=dict(bound=lower,method='Complete reverse pricing and exact feasible integer clustered route partition')
 if solution is not None:z['solution']=solution
 return z


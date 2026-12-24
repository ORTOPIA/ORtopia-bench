"""P0182. Enumerate elementary near-zero reduced-cost tours using complete reverse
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
def pool32(travel,early,late,g,load,Q,dep,end,C,p,s,lb,threshold,start,steps,limit):
 N=len(g)
 visits=np.zeros(len(load),np.uint8)
 stops=np.zeros(Q+2,np.int64)
 times=np.zeros(Q+2,np.float64)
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
  tm=max(early[v+1],times[level]+travel[stops[level-1]+1 if level else 0,v+1])
  if tm>late[v+1]+1.e-5:continue
  times[level+1]=tm
  prices[level+1]=prices[level]+d-p[h]
  total[level+1]=total[level]+d
  stops[level]=v
  if prices[level+1]+end[v]<=s+threshold and tm+travel[v+1,-1]<=late[-1]+1.e-5:
   rows[count,0]=total[level+1]+end[v]
   for k in range(level+1):rows[count,k+1]=stops[k]
   count+=1
   if count==limit:break
  pos[level+1]=0;rem[level+1]=rem[level]-w
  visits[h]=1;level+=1;scans+=1
 return rows[:count],pos[0],scans

def solve(n,d,a,out,deadline):
 assert n=='P0182-large'
 now=time.time()
 Q,g,load,dep,end,C,p0,K=network(n,d,a)
 N=len(g)
 from scipy.spatial.distance import cdist
 xy=a['points']
 zone=np.minimum(xy//6,3).astype(np.int32)@np.array([4,1])
 velocity=a['zone_speed'][zone[:,None],zone[None,:]]
 distance=cdist(xy,xy);travel=distance/velocity
 energy=distance*(.65+.27*velocity**2)
 early=a['earliest'];late=a['latest']
 def evalrow(row):
  path=np.array([0,*[int(v)+1 for v in row],N+1]);tm=0.;val=0.
  for i,j in zip(path,path[1:]):
   tm=max(early[j],tm+travel[i,j]);val+=energy[i,j]
   if tm>late[j]+1.e-7:return None
  if load[row].sum()>Q:return None
  return val
 def decode(paths):
  assert len(paths)<=K and sorted([x for path in paths for x in path])==list(range(N))
  src=[];dst=[];value=0.
  for row in paths:
   val=evalrow(row);assert val is not None;value+=val
   src.extend([0]+[v+1 for v in row])
   dst.extend([v+1 for v in row]+[N+1])
  return value,dict(origin=np.array(src),destination=np.array(dst))
 R=Path(__file__).resolve().parent
 files=list((R.parent/'runs').glob(n+'_*/route31.json'))+[R/'inputs31'/n/'route31.json',R/'localpriceP0182-large.json']
 prices=max((json.loads(f.read_bytes())for f in files if f.exists()),key=lambda c:c['lower_numerator'])
 assert prices['problem']==n and prices['Q']==Q and prices['scale']==SCALE
 p=np.asarray(prices['prices'],dtype=np.int64);s=prices['fixed'];assert s<=0
 rev=C.T.copy()
 x,_=dp31(Q,g,load,end,rev,np.argsort(rev,axis=1).astype(np.int32),p)
 lb=np.minimum.accumulate(x[:,:,0],axis=0)
 # Standard dual recertification using the full, non-elementary route minimum.
 z=int((lb[-1]+dep).min())
 lower=(int(p.sum())+(K if z<0 else math.ceil(load.sum()/Q))*z-1)/SCALE
 # Start from a through-route dual proposed by the previous pass.
 # Revalidate its minimum before using it as a bound.
 t=np.asarray(prices['through'],dtype=np.int64)
 p=p+np.min((t[:,1:]-s)*load[:,None]//np.arange(1,Q+1),axis=1)
 assert max(abs(p))<10**10
 x,_=dp31(Q,g,load,end,rev,np.argsort(rev,axis=1).astype(np.int32),p)
 lb=np.minimum.accumulate(x[:,:,0],axis=0)
 z=int((lb[-1]+dep).min())
 lower=max(lower,(int(p.sum())+(K if z<0 else math.ceil(load.sum()/Q))*z-1)/SCALE)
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
  res=linprog(-np.r_[np.ones(N),K,0],A_ub=A,b_ub=b/SCALE,bounds=[(-13.,13.)]*N+[(-13.,-s/SCALE),(0,.8)],method='highs-ds',options={'threads':1,'time_limit':20.})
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
  assert news<=0;trial=(int(newp.sum())+K*news-1)/SCALE
  if trial<lower-1:return False
  # Separate global certificate, independent of LP residual correction:
  # any strictly negative route in integer units has reduced cost <= -1.
  # Reverse q-route labels are optimistic lower bounds for the unvisited
  # suffix. Explore all remaining elementary extensions, in BOTH directions.
  assert max(abs(newp))<10**10 and abs(news)<10**10
  x,_=dp31(Q,g,load,end,rev,order,newp)
  newlb=np.minimum.accumulate(x[:,:,0],axis=0)
  negative,stop,scans=pool32(travel,early,late,g,load,Q,dep,end,C,newp,news,newlb,-1,0,2500000,1)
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
 order=np.argsort(rev,axis=1).astype(np.int32)
 for step,tau in enumerate([.08,.14,.2,.25,.26,.3,.35,.4,.41,.42,.43,.44]):
  if time.time()>deadline-70:break
  rows,stop,scans=pool32(travel,early,late,g,load,Q,dep,end,C,p,s,lb,round(tau*SCALE),0,3000000,300000)
  ingest(rows)
  print('pool',tau,stop,scans,len(rows),len(cols),round(time.time()-now,2),flush=True)
  if time.time()>deadline-60:break
  if stop==len(g) and len(rows)<300000 and scans<3000000:lift(round(tau*SCALE)) 
  if len(cols)>51000:break
 def reform(deadline):
  nonlocal solution,objective
  options=[R/'inputs31'/n/'solution.npz',R/'starts'/(n+'.npz')]
  options.extend(sorted((R.parent/'runs').glob(n+'_*/solution.npz')))
  paths=None
  for f in options:
   if not f.is_file():continue
   try:
    with np.load(f,allow_pickle=False)as q:
     e1=q['origin'];e2=q['destination']
     assert len(e1)==len(e2)
     child=dict(zip(e1,e2));candidate=[]
     for start in e2[e1==0]:
      row=[];u=int(start)
      while 1<=u<=N:
       row.append(int(u)-1);u=int(child[u]);assert len(row)<=Q
      assert u==N+1;candidate.append(row)
     val,sol=decode(candidate)
     if val<objective:paths=candidate;objective=val;solution=sol
   except (AssertionError,ValueError,IndexError,KeyError,OSError):continue
  if not paths:return
  print('split from verified history',objective,len(paths),flush=True)
  def keep(row,v):
   key=tuple(sorted(row))
   if key not in pool or v<pool[key][0]:pool[key]=(v,row)
  pool={}
  for v,row in cols.values():
   val=evalrow(row)
   if val!=None:keep(row,val)
  for row in paths:keep(row,evalrow(row))
  values=list(pool.values());keys=list(pool)
  M=len(values)
  index=np.fromiter((i for key in keys for i in key),dtype='i4')
  ptr=np.r_[0,np.cumsum([len(key)for key in keys])]
  mat=sparse.csc_matrix((np.ones(len(index)),index,ptr),shape=(N,M))
  deg=np.diff(ptr)
  candcost=np.array([v for v,row in values])
  rc=candcost-mat.T@p/SCALE
  # Soft pricing or restricted LP values never enter the global lower bound.
  rng=np.random.default_rng(182321)
  seen=set()
  for turn in range(2100):
   left=deadline-time.time()
   if left<16 or (objective-lower)<objective*.003:break
   coords=np.array([xy[np.array(row)+1].mean(axis=0)for row in paths])
   weights=np.asarray([max(.06,evalrow(row)-float(p[row].sum())/SCALE)for row in paths])
   anchor=rng.choice(len(paths),p=weights/weights.sum())
   centers=coords[anchor]
   if turn%3==2:centers=xy[int(rng.choice(paths[anchor]))+1]
   d2=((coords-centers)**2).sum(axis=1)
   if turn%7==6:d2*=rng.uniform(.65,1.3,len(paths))
   free=np.argsort(d2)[:(9,14,17,24,31,11,19)[turn%7]]
   free0=set(free.tolist());ids=sorted([j for h in free for j in paths[h]])
   stamp=tuple(ids)
   if stamp in seen:continue
   seen.add(stamp)
   valid=np.zeros(N);valid[ids]=1
   ix=np.flatnonzero(mat.T@valid==deg)
   if len(ix)<=len(free):continue
   partial=mat[:,ix][ids,:]
   bnds=[LinearConstraint(partial,1.,1.)]
   # Replacing selected tours by fewer or extra tours is allowed provided fleet is respected.
   if len(paths)-len(free)+len(ids)>K:
    bnds.append(LinearConstraint(np.ones(len(ix)),-np.inf,K-len(paths)+len(free)))
   cap=max(.1,min(left-13,(.6,1.1,1.5,2.7,3.4,1.,1.9)[turn%7]))
   sol=milp(rc[ix],integrality=1,bounds=Bounds(0,1),constraints=bnds,options={'threads':1,'mip_rel_gap':.00005,'time_limit':cap})
   if sol.x is None:continue
   chosen=ix[sol.x>.5]
   if len(chosen)+len(paths)-len(free)>K or not np.all(mat[:,chosen].sum(axis=1).A1==valid):continue
   if candcost[chosen].sum()+1.e-7>=sum(evalrow(paths[k])for k in free):continue
   candidate=[row for h,row in enumerate(paths)if h not in free0]+[values[i][1]for i in chosen]
   val,sol=decode(candidate)
   assert val>=lower
   if val<objective:
    paths=candidate;objective=val;solution=sol
    tmp=out/'path32_stage.npz';np.savez_compressed(tmp,**solution);tmp.replace(out/'path32_feasible.npz')
    print('repaired',turn,len(paths),val,100*(val-lower)/val,flush=True)
 reform(deadline)
 z=dict(bound=lower,method='Complete reverse pricing and exact feasible integer time-window route partition')
 if solution is not None:z['solution']=solution
 return z


"""P0122 finite route master with full elementary capacity pricing."""
import os,sys,time,json,hashlib,warnings,math
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from path31 import encode,SCALE,INF,dp31
from path32d import pool32
warnings.filterwarnings("ignore",message="Unrecognized options detected:.*threads.*")

def solve(n,d,a,out,deadline):
 assert n=='P0122-medium'
 import cvrp_sparse as api
 now=time.time();N,q,cap,K,D=api.routing_data(d)
 assert np.all(np.rint(q)==q)and np.all(q[1:]>0)and cap==round(cap)and N==100
 Q=int(cap);g=np.arange(N,dtype=np.int32)
 load=q[1:].astype(np.int64);dep=encode(D[0,1:]);end=encode(D[1:,0])
 C=encode(D[1:,1:].T);np.fill_diagonal(C,INF)
 rev=C.T.copy();order=np.argsort(rev,axis=1).astype(np.int32)
 travel=np.zeros((N+2,N+2));early=np.zeros(N+2);late=np.ones(N+2)
 # A radial price vector is a starting point only.
 p=(dep+end)*load//Q;s=0
 x,_=dp31(Q,g,load,end,rev,order,p)
 lb=np.minimum.accumulate(x[:,:,0],axis=0)
 z=int((lb[-1]+dep).min());lower=(int(p.sum())+K*min(z,0)-1)/SCALE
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
 def seed(route):
  if route[0]!=0 or route[-1]!=0:raise AssertionError
  seq=[int(v)-1 for v in route[1:-1]]
  if len(seq)!=len(set(seq)) or load[seq].sum()>Q:return
  val=sum(int(encode(D[i,j]))for i,j in zip(route,route[1:]))
  k=tuple(sorted(seq))
  if k not in cols or val<cols[k][0]:cols[k]=val,seq
 def accept(routes):
  nonlocal solution,objective
  try:val=api.routing_path_point(routes,N,q,Q,K,D)[-1]
  except (ValueError,IndexError):return
  if val>=objective:return
  rec=dict(objective_value=val,routes=routes,status='feasible_not_proven_optimal')
  chk=api.routing_check(d,rec)
  assert chk['passed'] and val>=lower
  objective=val;solution=rec
  (out/'candidate.json').write_text(json.dumps(rec))
  print('feasible',val,100*(val-lower)/val,flush=True)
 def master(limit):
  if limit<1:return
  keys=list(cols);idx=np.fromiter((i for key in keys for i in (*key,N)),dtype=np.int32)
  ptr=np.r_[0,np.cumsum([len(key)+1 for key in keys])]
  M=sparse.csc_matrix((np.ones(len(idx)),idx,ptr),shape=(N+1,len(keys)))
  vals=list(cols.values())
  # Retain all routes with useful reduced price plus every incumbent route.
  c=np.array([v[0]for v in vals],float)/SCALE
  c-=M.T@np.r_[p,0]/SCALE
  res=milp(c,integrality=1,bounds=Bounds(0.,1.),constraints=LinearConstraint(M,np.r_[np.ones(N),0],np.r_[np.ones(N),K]),options={'threads':1,'mip_rel_gap':.000002,'time_limit':float(limit)})
  print('master',len(cols),res.status,round(time.time()-now,2),flush=True)
  if res.x is not None:
   routes=[[0,*[int(v)+1 for v in vals[k][1]],0]for k in np.flatnonzero(res.x>.5)]
   accept(routes)
 for v in range(1,N+1):seed([0,v,0])
 start=d['mathematical_model_data']['initial_routes'];accept(start)
 for row in start:seed(row)
 for f in (Path(__file__).resolve().parent.parent/'runs').glob(n+'_*/result.json'):
  try:
   routes=json.loads(f.read_bytes())['routes']
   accept(routes)
   for row in routes:seed(row)
  except (ValueError,KeyError,AssertionError,TypeError):pass
 for k,tau in enumerate([1.8,1.8,1.7,1.5,1.5,1.5,1.4,1.4,1.3,1.4,1.5,1.5,1.7,1.7,1.9]):
  if time.time()>deadline-24:break
  rows,stop,scans=pool32(travel,early,late,g,load,Q,dep,end,C,p,s,lb,round(tau*SCALE),0,5000000,300000)
  ingest(rows)
  print('pool',tau,stop,scans,len(rows),len(cols),round(time.time()-now,2),flush=True)
  if stop==len(g)and len(rows)<300000 and scans<5000000:lift(round(tau*SCALE))
  else:break
  if k in (14,)and len(cols)<50000:master(min(4,deadline-time.time()-18))
  if objective-lower<.001 or len(cols)>53000:break
 def cuts33():
  import itertools
  nonlocal lower
  cuts=[];known=set()
  tr=np.array(list(itertools.combinations(range(N),3)),np.int32)
  for it in range(40):
   if time.time()>deadline-28:break
   keys=list(cols);idx=np.fromiter((i for key in keys for i in key),dtype=np.int32)
   ptr=np.r_[0,np.cumsum([len(key)for key in keys])]
   A=sparse.csc_matrix((np.ones(len(idx)),idx,ptr),shape=(N,len(keys)))
   cost=np.array([v[0]for v in cols.values()],float)
   if cuts:
    rows=np.ravel(cuts)
    H=sparse.csr_matrix((np.ones(len(rows)),rows,np.arange(0,len(rows)+1,3)),shape=(len(cuts),N))
    T=H@A
    T.data=(T.data>=2).astype(float);T.eliminate_zeros()
    B=sparse.vstack([sparse.csr_matrix(np.ones((1,len(keys)))),T],format='csr')
   else:B=sparse.csr_matrix(np.ones((1,len(keys))))
   rhs=np.r_[K,np.ones(len(cuts))]
   res=linprog(cost/SCALE,A_eq=A,b_eq=np.ones(N),A_ub=B,b_ub=rhs,bounds=(0,None),method='highs-ds',options={'threads':1,'time_limit':12.})
   if not res.success:break
   # A triple of customers can appear two-or-more at a time in at most
   # one selected route. Nonpositive duals make ignoring cuts safe in pricing.
   dual=np.floor(res.eqlin.marginals*SCALE).astype(np.int64)
   w=np.minimum(0,np.floor(res.ineqlin.marginals*SCALE).astype(np.int64))
   assert max(abs(dual))<10**10 and max(abs(w))<10**10
   x,_=dp31(Q,g,load,end,rev,order,dual)
   lab=np.minimum.accumulate(x[:,:,0],axis=0)
   rr,stop,scans=pool32(travel,early,late,g,load,Q,dep,end,C,dual,int(w[0]),lab,-1,0,3800000,320000)
   if len(rr)>=320000 or stop!=N or scans>=3800000:break
   old=len(cols)
   if len(rr):ingest(rr)
   if cuts and len(rr):
    sel=rr[:,1:]
    cnt=np.zeros((len(rr),N+1),np.uint8)
    cnt[np.arange(len(rr))[:,None],sel]=1
    excess=rr[:,0]-cnt[:,:N].astype(np.int64)@dual-int(w[0])
    for (u,v,h),z in zip(cuts,w[1:]):
     if z<0:excess-=z*((cnt[:,u]+cnt[:,v]+cnt[:,h])>=2)
    deficit=min(int(excess.min()),0)
   elif len(rr):deficit=min(0,min(int(row[0])-int(dual[row[1:][row[1:]>=0]].sum())-int(w[0])for row in rr))
   else:deficit=0
   w[0]+=deficit
   cert=(int(dual.sum())+K*int(w[0])+int(w[1:].sum())-1)/SCALE
   print('triple certificate',it,cert,len(cuts),len(rr),deficit,len(cols),flush=True)
   if cert>lower:
    lower=cert
    record=dict(lower=cert,prices=dual.tolist(),fleet_price=int(w[0]),scale=SCALE,states=scans,
      triples=cuts,penalties=w[1:].tolist(),all_start_endpoints=stop,negative_elementary_routes=0,capacity=Q,vehicles=K)
    (out/'certified32.json').write_text(json.dumps(record))
   if len(cols)>old or deficit<-1:continue
   use=np.flatnonzero(res.x>1.e-7)
   M=A[:,use].toarray().astype(bool);wt=res.x[use]
   pair=(M*wt)@M.T
   i,j,k=tr.T
   upper=pair[i,j]+pair[j,k]+pair[i,k]-1
   ids=np.flatnonzero(upper>1.e-6)
   gap=upper[ids]-2*wt@(M[i[ids]]&M[j[ids]]&M[k[ids]]).T
   ok=np.flatnonzero(gap>1.e-6)
   if not len(ok):break
   added=0
   for pos in ok[np.argsort(-gap[ok])]:
    lng=tuple(tr[ids[pos]].tolist())
    if lng not in known:cuts.append(lng);known.add(lng);added+=1
    if added>=30:break
   if not added:break
 cuts33()
 if time.time()<deadline-18 and objective-lower>.001:master(min(250.,deadline-time.time()-15))
 assert solution is not None and lower<=objective
 print('final',lower,objective,'width',100*(objective-lower)/objective,flush=True)
 return dict(bound=lower,primal=solution)

if __name__=='__main__':
 n,src,target,secs=sys.argv[1:];src=Path(src);target=Path(target)
 deadline=time.time()+min(float(secs),float(os.environ['OR_UNTIL'])-time.monotonic())-25
 js=src.read_bytes()
 assert hashlib.sha256(js).hexdigest()=='db02ceacc2baf33cc17dbbba1bd72b897b639fd401b1c34c2b56391a45044108'
 result=solve(n,json.loads(js),None,target.parent,deadline)
 cert=target.parent/'certified32.json'
 evidence=dict(file=cert.name,sha256=hashlib.sha256(cert.read_bytes()).hexdigest(),
   method='Every elementary path priced, full-cover feasibility verified by original checker',
   candidate_sha256=hashlib.sha256((target.parent/'candidate.json').read_bytes()).hexdigest())
 z=dict(problem_id='P0122',instance_sha256=hashlib.sha256(js).hexdigest(),sense='min',method='Full integral capacity pricing with elementary verification',lower_bound=result['bound'],upper_bound=result['primal']['objective_value'],independently_checked=True,evidence=evidence)
 target.write_text(json.dumps(z))


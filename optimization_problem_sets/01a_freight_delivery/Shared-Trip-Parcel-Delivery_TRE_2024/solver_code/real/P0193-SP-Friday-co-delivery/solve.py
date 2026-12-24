from pathlib import Path
import subprocess,sys,json,collections,itertools,math,time
sys.path.insert(0,str(Path.home()/'optimization_runs/shared-tools/highs-cp312'))
import highspy as hs,numpy as np
x=json.load(open('input.json'));n=len(x['postal']);m=len(x['drivers']);u=x['van_count']
v=[n,m,u,x['van_slots'],x['private_slots'],x['vehicle_fixed'],x['vehicle_metre'],x['detour_rate'],x['parcel_fee'],x['stop_seconds'],60*x['extension'],60*x['van_limit'],*itertools.chain(*x['metres'])]
for r,d in zip(x['ready'],x['due']):v.extend([r*60,d*60])
for a in x['drivers']:v.extend([a['start_min']*60,a['finish_min']*60,a['to_hub'],a['direct'],*a['terminal']])
raw=iter(subprocess.check_output([sys.argv[1]],text=True,input=' '.join(map(str,v))).splitlines())
cols=[];native=[];reduced=[]
for i in range(m+1):
 vehicle,c,k=map(int,next(raw).split());assert vehicle==i
 native.append(c);reduced.append(k)
 for _ in range(k):
  mask,cost,code=map(int,next(raw).split());seq=[]
  while code:seq.append(code%32);code//=32
  cols.append((i,mask,cost,list(reversed(seq))))
size=len(cols);M=100000000;full=(1<<n)-1
def make(ids,left,available,drivers):
 ids=[k for k in ids if cols[k][1]&left==cols[k][1] and (cols[k][0]==m and available or cols[k][0] in drivers)]
 lp=hs.Highs();lp.setOptionValue('output_flag',False);lp.setOptionValue('threads',1);lp.setOptionValue('solver','simplex')
 starts=[0];indexes=[];costs=[]
 for k in ids:
  t,s,c,l=cols[k]
  indexes.extend(v-1 for v in l);indexes.append(n+t)
  starts.append(len(indexes));costs.append(c)
 for j in range(n):
  if left>>j&1:costs.append(M);indexes.append(j);starts.append(len(indexes))
 b=[(left>>i)&1 for i in range(n)];a=b+[-hs.kHighsInf]*(m+1);b+= [int(i in drivers) for i in range(m)]+[available]
 lp.addRows(len(a),np.array(a,float),np.array(b,float),0,np.zeros(len(a)+1,np.int32),np.empty(0,np.int32),np.empty(0,float))
 q=len(costs)
 lp.addCols(q,np.array(costs,float),np.zeros(q),np.full(q,hs.kHighsInf),len(indexes),np.array(starts,np.int32),np.array(indexes,np.int32),np.ones(len(indexes)))
 lp.run()
 assert lp.getModelStatus()==hs.HighsModelStatus.kOptimal
 return lp,ids,b
def tree(scope):
 best=M;ans=None;nodes=0
 def go(ids,left,available,drivers,cost,chosen):
  nonlocal best,ans,nodes
  nodes+=1
  if nodes%50==0:print('nodes',nodes,best,flush=True)
  if not left:
   if cost<best:best=cost;ans=chosen
   return dict(done=True)
  lp,ids,b=make(ids,left,available,drivers)
  sol=lp.getSolution();v=sol.col_value
  p=[math.floor(a*100000+1e-5) for a in sol.row_dual]
  for j in range(n,len(p)):p[j]=min(0,p[j])
  for k in ids:
   t,mask,c,l=cols[k];excess=sum(p[j-1] for j in l)+p[n+t]-100000*c
   if excess>0:p[l[0]-1]-=excess
  low=cost+(sum(q*w for q,w in zip(p,b))+99999)//100000
  if low>=best:return {'p':p}
  frac=sorted((abs(val-.5),k) for k,val in zip(ids,v) if 1e-7<val<1-1e-7)
  if not frac:
   selected=[k for k,val in zip(ids,v) if val>.5]
   val=cost+sum(cols[k][2] for k in selected)
   assert sum(cols[k][1] for k in selected)==left and val==low
   if val<best:best=val;ans=chosen+selected
   return {'p':p}
  k=frac[0][1];t,s,c,l=cols[k];del lp
  incl=go(ids,left^s,available-int(t==m),drivers-{t},cost+c,chosen+[k])
  excl=go([k1 for k1 in ids if k1!=k],left,available,drivers,cost,chosen)
  return dict(split=[t,s],yes=incl,no=excl)
 cert=go(scope,full,u,set(range(m)),0,[])
 return dict(nodes=nodes,objective=best,solution=[cols[k] for k in ans] if ans!=None else None,proof=cert)
z={'native':native,'minimal':reduced,'primary':tree(list(range(size))),'one_parcel':tree([k for k,(i,s,c,l) in enumerate(cols) if i==m or len(l)<=1])}
json.dump(z,open('solution.json','w'))
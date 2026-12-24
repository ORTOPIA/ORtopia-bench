from price import *
import sys,base64,io,subprocess
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csc_matrix
A,G=costs(src)
XY=A['xy'];delta=XY[:,None]-XY[None,:];dist=np.linalg.norm(delta,axis=2)*(1+.035*np.abs(np.sin(.13*(XY[:,0,None]+XY[None,:,1]))))
terrain=.06*(1+np.sin(.20*XY[:,0,None]-.16*XY[None,:,1]))
E=np.array([dist*(1+terrain),dist*(1.11+terrain+.03*np.cos(.1*delta[:,:,0]))])
TT=np.array([np.maximum(5,np.ceil(dist)),np.maximum(5,np.ceil(1.17*dist+1))]);TT[:,0,0]=0
Q=A['demand'];s0=dict(np.load(B/'incumbent.npz'))
@njit(cache=True)
def evaluate(paths,steps,energy,charges,vehicle):
 eff,cap,reserve,power,deadline,start,post=vehicle
 count=len(paths);cost=np.full(count,1.e9);fill=np.zeros((count,19))
 phase=np.zeros(19,np.int64);use=np.zeros(19)
 for z in range(count):
  path=paths[z]
  tm=start;length=0;cur=0;total=0.
  for i in range(len(path)):
   j=path[i];ph=int(tm>=11.5);phase[i]=ph
   use[i]=eff*energy[ph,cur,j]
   total+=use[i]
   tm+=steps[ph,cur,j]+Aservice[cur]
   cur=j
   if j==0:break
   length+=1
  if tm>deadline:continue
  soc=cap;ok=True
  for i in range(length+1):
   node=path[i-1] if i else 0
   if i>0 and charges[node]>0:
    demand=0.
    for k in range(i,length+1):
     demand+=use[k]
     if k==length or charges[path[k]]>0:break
    if soc-demand<reserve-1.e-8:
     left=0.
     for k in range(i,length+1):left+=use[k]
     amount=min(cap-soc,left+reserve+1.e-7-soc)
     tm+=2+amount/min(power,charges[node])
     soc+=amount;fill[z,i]=amount
   soc-=use[i]
   if soc<reserve-1.e-8:ok=False;break
  if ok and tm<=deadline and cap-soc<=min(power,3.3)*(post-tm)+1.e-7:
   cost[z]=total
 return cost,fill
Aservice=A['service_time']
def evalv(v,paths):
 values=tuple(float(A[k][v])for k in ['efficiency','battery','reserve','power','deadline','start','post_deadline'])
 return evaluate(paths,TT,E,A['charge_power'],values)
def emit(routes,name):
 v={k:np.zeros_like(z)for k,z in s0.items()};v['setup']=v['setup'].astype(float)
 assert len(routes)==34
 active=np.r_[0,np.arange(1,202),np.full(17,202),203];active=np.flatnonzero(A['charge_power'][active]>0)
 rank={x:i for i,x in enumerate(active)}
 arcs=[]
 for k,path in enumerate(routes):
  soc=A['battery'][k];tm=A['start'][k]*1.
  values,charge=evalv(k,np.array([list(path)+[0]],dtype=np.int16))
  assert values[0]<1.e8,(k,path)
  cur=0
  for index,j in enumerate(list(path)+[0]):
   phase=int(tm>=11.5)
   u=charge[0,index]
   v['time'][k,cur]=tm;v['battery'][k,cur]=soc
   arcs.append([k,cur,j if j else 219,phase])
   if u>1.e-8:
    assert phase==1
    v['setup'][k,rank[cur]]=1;v['charge'][k,rank[cur]-1]=u
    tm+=2+u/min(A['power'][k],A['charge_power'][cur])
   tm+=TT[phase,cur,j]+Aservice[cur];soc+=u-E[phase,cur,j]*A['efficiency'][k]
   cur=j
  v['time'][k,219]=tm;v['battery'][k,219]=soc
 for k,vec in zip(['vehicle','source','dest','phase'],np.array(arcs,dtype=np.int64).T):v[k]=vec
 raw=io.BytesIO();np.savez_compressed(raw,**v)
 f=B/(name+'.json');f.write_text(json.dumps(dict(npz_base64=base64.b64encode(raw.getvalue()).decode())))
 c=B.parents[3]/'base/P0160/solver_code/check_feasibility.py'
 z=subprocess.run([sys.executable,'-B',str(c),'--strict','--scale','large','--instance',str(src/'instance.json'),'--solution',str(f)],capture_output=True)
 print(z.returncode,z.stdout[:380],z.stderr[-140:],flush=True)
 if z.returncode==0:
  (B/(name+'.strict')).write_bytes(z.stdout)
 return z.returncode
def baseline(v):
 ids=np.where(s0['vehicle']==v)[0]
 nxt=dict(zip(s0['source'][ids],s0['dest'][ids]))
 route=[];j=nxt[0]
 while j!=219:
  route.append(int(j));j=nxt[j]
 return route
def solve(choices,seconds,name):
 k=len(choices)
 ptr=[0];idx=[];values=[]
 for (v,subset),(value,path)in choices.items():
  idx.extend([j-1 for j in path]);idx.append(201+v);ptr.append(len(idx));values.append(value)
 M=csc_matrix((np.ones(len(idx)),idx,ptr),shape=(235,k))
 print('pool',M.shape,M.nnz,flush=True)
 lo=np.r_[np.ones(201),np.zeros(34)]
 u=np.ones(235)
 m=milp(np.array(values),integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(M,lo,u),options={'threads':1,'time_limit':seconds,'mip_rel_gap':.0001,'disp':True})
 print(m.message,m.fun,m.mip_dual_bound,flush=True)
 if m.x is not None:
  routes=[[]for _ in range(34)]
  for (key,(value,path)),x in zip(choices.items(),m.x):
   if x>.5:routes[key[0]]=path
  emit(routes,name)
def collect(prefixes):
 choices={}
 for v in range(34):
  old=baseline(v)
  if not old:continue
  c=evalv(v,np.array([old+[0]],dtype=np.int16))[0][0]
  print('seed',v,c)
  if c<1.e8:choices[v,tuple(sorted(old))]=c,old
 pi=np.load(B/'bestB.npz')
 base=pi['pi'];fees=pi['fees']
 for prefix in prefixes:
  for v in range(34):
   rows=np.load(B/(prefix+str(v)+'.npy'))
   c,fill=evalv(v,rows)
   idx=np.where((c<1.e8)&(c-(base[rows].sum(1)+fees[v])/1e6<=1.55))[0]
   for i in idx:
    path=[int(x)for x in rows[i]if x]
    key=v,tuple(sorted(path))
    if key not in choices or choices[key][0]>c[i]:choices[key]=float(c[i]),path
 print('unique',len(choices),flush=True)
 return choices
if __name__=='__main__':
 orig=dict(np.load(io.BytesIO(base64.b64decode(json.loads((B/'small.json').read_bytes())['npz_base64']))))
 s0=orig
 opts=collect(['mid','focus','paths'])
 solve(opts,480,'mixed')

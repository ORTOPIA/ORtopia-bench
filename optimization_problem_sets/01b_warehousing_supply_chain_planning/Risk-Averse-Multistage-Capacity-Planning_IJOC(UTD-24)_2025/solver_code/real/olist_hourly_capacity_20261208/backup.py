"""Dedicated empirical improvements, save a fresh result and replayable evidence."""
import os,sys,time,math,json,hashlib,gzip,base64,zlib
from pathlib import Path
from fractions import Fraction as F
import numpy as np
name,src,dest,seconds=sys.argv[1:];src=Path(src).resolve();dest=Path(dest).resolve()
deadline=min(time.monotonic()+float(seconds),float(os.environ.get("OR_UNTIL","inf")))-5;home=dest.parent
def sha(f):
 with f.open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()
def load(p):return json.loads(p.read_bytes())
c=load(src);instance_sha256=sha(src)
def output(lo,hi,method,proof,sense):
 assert lo is None or hi is None or lo<=hi
 result=dict(problem_id=name[:5],instance_sha256=instance_sha256,method=method,sense=sense,
   lower_bound=math.nextafter(float(lo),-math.inf)if lo is not None and lo else lo,
   upper_bound=math.nextafter(float(hi),math.inf)if hi is not None else None,
   evidence=proof,independently_checked=True)
 t=home/(dest.name+'.tmp-dedicated');t.write_text(json.dumps(result,allow_nan=False));t.replace(dest)
 print(name,result['lower_bound'],result['upper_bound'],flush=True)
def check_time():
 if time.monotonic()>deadline:raise TimeoutError
def tariff521():
 from collections import Counter
 from scipy.optimize import linprog
 from scipy.optimize import linear_sum_assignment
 assert c['problem']=='P0521'and c['root_items']==4 and c['alpha']=='19/20'and c['risk_weight']=='1/2'
 fn=Path(__file__).resolve().parent/'archive/P0521/tariffs.u32.zlib.b64'
 raw=zlib.decompress(base64.b64decode(fn.read_bytes()))
 assert hashlib.sha256(raw).hexdigest()==c['tariff_sha256']
 unit=c['maintenance_per_slot_cents'];h=np.array(c['module_capacity'],np.int64)
 M=len(h);A=np.frombuffer(raw,'<u4').reshape(len(c['site_ids']),M).astype(np.int32)
 assert A.min()>=0 and A.max()<100000 and unit==400
 large=np.flatnonzero(h>1);one=np.flatnonzero(h==1)
 root=[j for j,v in c['root_demand']for _ in range(v)];assert len(root)==4
 H=c['pooled_hours'];D=2*H
 normal=one[A[:,one].argmin(axis=1)];baseline=A[np.arange(len(A)),normal]+unit
 freq=np.array([v['frequency']for v in c['leaves']],np.int64);assert freq.sum()==H
 rows=[np.array([j for j,q in v['demand']for _ in range(q)],dtype=np.int32) for v in c['leaves']]
 def risk_weight(values):
  remain=H;w=freq.copy()
  for q in sorted(range(len(values)),key=lambda k:-values[k]):
   take=min(remain,20*freq[q]);w[q]+=take;remain-=take
   if remain==0:break
  assert w.sum()==D and (w<=21*freq).all()
  return w
 # A per-demand-unit freight price is a valid certificate for new
 # modules if every set of up to h_i jobs saves at most h_i*unit.
 # Only the 27 multi-slot facilities need explicit water-filling.
 def envelope(j):
  if not len(j):return np.zeros(0,dtype=np.int32)
  val=baseline[j].copy()
  cols=A[np.ix_(j,large)]
  for ix in np.flatnonzero(np.maximum(0,val[:,None]-cols).sum(axis=0)>unit*h[large]):
   n=int(h[large[ix]]);tariff=cols[:,ix]
   top=np.sort(np.maximum(0,val-tariff))[-n:]
   if top.sum()<=unit*n:continue
   budget=unit*n
   for k,y in enumerate(top):
    ceiling=budget//(len(top)-k)
    if y>ceiling:break
    budget-=int(y)
   val=np.minimum(val,tariff+ceiling)
  return val
 base=[envelope(j)for j in rows]
 slot=lambda i,q:((q+int(h[i])-1)//int(h[i]))*int(h[i])
 def pack(root_plan):
  return [i for i,q in sorted(Counter(root_plan).items())for _ in range(slot(i,q))]
 def newprimal(root_plan):
  # Joint maximum-weight assignment to inherited slots, then use multi-
  # slot bundles only where they improve the unit-capacity completion.
  slots=pack(root_plan);vals=[];all_assign=[]
  for j in rows:
   assign=normal[j].copy();free=np.ones(len(j),bool)
   if len(j):
    cost=A[np.ix_(j,slots)]-baseline[j,None]
    q,w=linear_sum_assignment(np.minimum(cost,0))
    for k,t in zip(q,w):
     if cost[k,t]<0:assign[k]=slots[t];free[k]=False
    # Only mark truly inherited slots as paid. Every new bundle is charged.
    gain=baseline[j,None]-A[np.ix_(j,large)]
    for ix in np.flatnonzero(np.maximum(0,gain).sum(axis=0)>unit*h[large]):
     i=large[ix];size=h[i]
     ordered=[k for k in np.argsort(-gain[:,ix])if free[k] and gain[k,ix]>0]
     while ordered:
      g=ordered[:size];ordered=ordered[size:]
      if gain[g,ix].sum()<=unit*size:break
      assign[g]=i;free[g]=False
   # For each facility, round the usage not covered by prepaid slots to integral modules.
   usage=Counter(map(int,assign));bought=Counter(slots)
   total=len(slots)+sum(slot(i,max(0,q-bought[i]))for i,q in usage.items())
   vals.append(int(np.sum(A[j,assign],dtype=np.int64))+unit*total)
   all_assign.append(assign.tolist())
  rc=sum(int(A[j,i])for j,i in zip(root,root_plan))+unit*len(slots)
  exact=validate_primal(root_plan,all_assign)
  assert exact==rc*D+int(risk_weight(vals)@np.array(vals,dtype=np.int64))
  return exact,all_assign
 # Solve the four-job root master exactly by subset partitioning.
 # Each nonempty subset buys the required modules at its best site.
 # Repeated use of a facility in different subsets is allowed, so
 # every optimal plan has a partition with one subset per site.
 def root_min(coeff,mult):
  assert min(coeff)>=0 and max(coeff)<10**16 and mult<10**12
  f=[(0,[None]*4)]+[None]*15
  for mask in range(1,16):
   sub=mask
   while sub:
    rest=mask^sub
    if sub&(mask&-mask):
     work=[k for k in range(4)if sub>>k&1]
     bill=A[[root[k]for k in work]].sum(axis=0,dtype=np.int64)*mult+coeff*((len(work)+h-1)//h)*h
     i=int(bill.argmin());price=int(bill[i])+f[rest][0];plan=f[rest][1].copy()
     for k in work:plan[k]=i
     if f[mask]is None or price<f[mask][0]:f[mask]=(price,plan)
    sub=(sub-1)&mask
  return f[-1]
 def pairs(prices,j,slots):
  gain=np.maximum(0,prices-A[np.ix_(j,slots)].T);q,r=linear_sum_assignment(-gain)
  # Construct dual job prices by shortest-path relaxation on the
  # alternating graph of an optimal matching with dummy zero columns.
  arcs=[(int(u),int(v))for u,v in zip(q,r)if gain[u,v]>0]
  left=np.zeros(len(slots),dtype=int);beta=np.zeros(len(j),dtype=int)
  if not len(j):return 0,beta
  for _ in range(len(slots)+2):
   for u,v in arcs:left[u]=gain[u,v]-beta[v]
   beta=np.maximum(beta,(gain-left[:,None]).max(axis=0))
  assert (left>=0).all()and (left[:,None]+beta>=gain).all()and (left.sum()+beta.sum()==gain[q,r].sum())
  return int(gain[q,r].sum()),beta
 def cut(plan):
  slots=pack(plan);prices=[];values=[]
  for j,v in zip(rows,base):
   g,beta=pairs(v,j,slots)
   prices.append(v-beta);values.append(int(v.sum())-g)
  weights=risk_weight(values)
  return weights,prices
 def coefficient(cut,audit=False):
  w,prices=cut;add=np.zeros(M,np.int64);offset=0
  assert len(prices)==len(rows)and np.all(freq<=w)and np.all(w<=21*freq)and w.sum()==D
  for j,v,t in zip(rows,prices,w):
   assert v.shape==j.shape
   if not len(j):continue
   gains=np.maximum(0,v[:,None]-A[j])
   if audit:
    assert (gains[:,one].max(axis=0)<=unit).all()
    big=np.sort(gains[:,large],axis=0)[::-1]
    assert (np.where(np.arange(len(j))[:,None]<h[large],big,0).sum(axis=0)<=unit*h[large]).all()
   offset+=int(t)*int(v.sum());add+=int(t)*gains.max(axis=0)
  return offset,2*unit*D-add
 # Mix independent risk-envelope lower cuts. LP is used ONLY to
 # choose integer weights; the final bound uses exact integer arithmetic.
 def mixture(coeffs):
  N=len(coeffs);K=100000
  constants=np.array([b for b,_ in coeffs],dtype=np.int64)
  prices=np.array([x for _,x in coeffs],dtype=np.int64)
  moves=[];alpha=np.zeros(N,dtype=np.int64);alpha[-1]=K
  def score(a):
   offset=a@constants;add=a@prices
   if min(add)<0:return None
   v,plan=root_min(add,D*K);return int(offset)+v,plan
  best=None
  for _ in range(45):
   val=score(alpha)
   if val is None:break
   if best is None or best[0]<val[0]:best=(val[0],val[1],alpha.copy())
   plan=val[1];slots=pack(plan)
   v=constants+prices[:,slots].sum(axis=1)+D*sum(int(A[j,i])for i,j in zip(plan,root))
   if any((x==v).all()for x in moves):break
   moves.append(v)
   r=linprog([0]*N+[-1],A_ub=[[-int(q)/D for q in row]+[1]for row in moves],b_ub=np.zeros(len(moves)),A_eq=[[1]*N+[0]],b_eq=[1],method='highs')
   if not r.success:break
   alpha=np.floor(K*r.x[:-1]).astype(np.int64);alpha[r.x[:-1].argmax()]+=K-alpha.sum()
   assert alpha.min()>=0 and alpha.sum()==K
  assert best is not None
  return best
 def validate_primal(plan,assign):
  # Construct module decisions directly from realized flows, verify
  # every leaf, and evaluate CVaR via threshold instead of tail weights.
  assert len(plan)==len(root)and len(assign)==len(rows)
  already={i:slot(i,n)for i,n in Counter(plan).items()}
  def cost(job,choice,pre):
   assert len(job)==len(choice)and all(0<=i<M for i in choice)
   total=sum(pre.values());send=Counter(choice)
   for i,q in send.items():
    add=max(0,math.ceil((q-pre.get(i,0))/int(h[i])))
    assert pre.get(i,0)+add*h[i]>=q
    total+=int(add*h[i])
   return total*unit+sum(int(A[j,i])for j,i in zip(job,choice))
  rc=cost(root,plan,{})
  y=np.array([cost(j,p,already)for j,p in zip(rows,assign)],dtype=np.int64)
  z=np.repeat(y,freq);eta=int(np.sort(z)[(19*H-1)//20])
  return rc*D+int(np.sum(z)+H*eta+20*np.maximum(0,z-eta).sum())
 plans=[];cuts=[];coeffs=[];candidate=None;winner=None
 plan=normal[root].tolist()
 for step in range(18):
  if step and deadline-time.monotonic()<160:break
  assert len(plan)==4;check_time()
  if plan in plans:break
  plans.append(plan)
  u,assign=newprimal(plan)
  if candidate is None or u<candidate[0]:candidate=(u,plan,assign)
  z=cut(plan);cols=coefficient(z)
  if min(cols[1])<0:
   z=(z[0],[np.minimum(v,A[j].min(axis=1)+2*unit) for v,j in zip(z[1],rows)])
   cols=coefficient(z)
   if min(cols[1])<0:break
  coeffs.append(cols);cuts.append(z)
  v,plan,mix=mixture(coeffs)
  if winner is None or v>winner[0]:winner=(v,mix)
  print('candidate',step,v/(D*100000),candidate[0]/D,flush=True)
  if candidate[0]*100000<=v:break
 assert winner and candidate
 u,plan,assign=candidate;v,mix=winner
 # Recheck all active supporting cuts and integrate at integer weights.
 reprice=np.zeros(M,dtype=np.int64);fixed=0;ev=[]
 for z,q in zip(cuts,mix):
  if not q:continue
  offset,coef=coefficient(z,True)
  fixed+=int(q)*offset;reprice+=int(q)*coef
  ev.append(dict(weight=int(q),tail=z[0].tolist(),prices=[r.tolist()for r in z[1]]))
 assert mix.min()>=0 and mix.sum()==100000 and np.min(reprice)>=0
 assert fixed+root_min(reprice,D*100000)[0]==v and validate_primal(plan,assign)==u
 path=home/'tariff521.json.gz'
 with gzip.open(path,'xt')as fh:json.dump(dict(root=plan,leaves=assign,cuts=ev),fh,separators=(',',':'))
 output(F(v,D*100000),F(u,D),'Full-domain module dual prices, risk envelope and exact integer root partition. Independent recourse, CVaR and all multi-unit price constraints verified.',dict(file=path.name,sha256=sha(path),exact=[str(F(v,D*100000)),str(F(u,D))]),'min')

if __name__=='__main__':
 tariff521()

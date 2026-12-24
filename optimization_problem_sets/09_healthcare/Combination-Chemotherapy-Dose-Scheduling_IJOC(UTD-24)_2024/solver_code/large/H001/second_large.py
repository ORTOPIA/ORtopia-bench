"""Additional exact certificates for H001. No model or public checker changes."""
import hashlib,sys,os,time,json,math
from pathlib import Path
from fractions import Fraction as F
import numpy as np
n,src,dest,sec=sys.argv[1:];src=Path(src).resolve();dest=Path(dest).resolve();wd=dest.parent
root=Path(os.environ['OR_ROOT']);sys.path.insert(0,str(root/'hard'))
until=min(time.monotonic()+float(sec),float(os.environ.get('OR_UNTIL','inf')))-8
def left():return until-time.monotonic()
def read(p):return json.loads(Path(p).read_bytes())
def sha(p):
 with p.open('rb')as fin:return hashlib.file_digest(fin,'sha256').hexdigest()
J=read(root/'jobs.json')[n];path=src.parent/'data.npz'
assert [sha(src),sha(path)]==J['sha']
d=read(src)
with np.load(path,allow_pickle=False)as data:a=dict(data)
assert d['array_sha256']==J['sha'][1] and d['case']=='H001' and d['problem']==n[:5]
def save(lo,hi,method,evidence):
 assert F(lo)<=F(hi)
 obj=dict(lower_bound=str(lo),upper_bound=str(hi),replay=True,inputs=J['sha'],instance_sha256=J['sha'][0],method=method,evidence=evidence)
 tmp=wd/'secondary.write.tmp';tmp.write_text(json.dumps(obj,allow_nan=False));tmp.replace(dest)
 print('independently replayed',n,float(lo),float(hi),flush=True)
def relax437():
 # The terminal objective is a constant minus a sum of positive
 # weighted exposures (convex functions of all individual actions).
 # Price the single shared resource. Drop chance/health constraints.
 # On every fixed subset of active middle-agent days the feasible
 # action polytope is a product of daily polygons and simplices.
 # Its maximum gain minus price*usage is attained at a vertex.
 p,N=d['patients'],d['steps'];R=d['stock_units_per_patient']*p
 assert N==96 and p==6144 and R==614400 and a['eta'].min()>0 and a['eta'].max()<=100
 assert d['dose_resource_weights']==[1,2,1]
 par=d['formal_parameters']
 assert par['effect_threshold']==['1/4','1/4','1/2'] and par['daily_limits']==[3,3,3] and par['rates']==[2,3,2]
 assert par['concentration_retention']==['1/2','3/4','1/2']and par['tumor_retention']=='63/64'
 assert J['sha'][0]=='6db41690be92b2cd2eb92745507df65da8fe07f10761ba794ea777cc71a564c6'
 G=F(63,64);Q=10**10;nd=N//4
 init=a['P0'][:,0].astype('i8');limit=a['Pinf'][:,0].astype('i8')
 constant=int(limit.sum())+G**N*int((init-limit).sum())
 # For each active integral agent slot subtract at least the threshold
 # loss in its next two exposure periods. These windows are disjoint.
 # For middle-agent vertices the dose is three and windows of nine
 # periods are disjoint, even if successive active days choose slots
 # three and zero. All omitted threshold losses are nonnegative.
 choices={0:((0,0),(2,0),(0,2),(2,1),(1,2)),2:((0,0),(2,0),(0,2),(2,1),(1,2)),1:((0,0,0,0),(3,0,0,0),(0,3,0,0),(0,0,3,0),(0,0,0,3))}
 coeff={};prices={}
 for j,actions in choices.items():
  decay=F(par['concentration_retention'][j]);theta=F(par['effect_threshold'][j])
  h=9 if j==1 else 2
  table=np.zeros((nd,len(actions),3),'i8')
  for q in range(3):
   rate=F(126-(2*q+3*j)%5,128)
   w=[G**(N-t-1)*rate**t/128 for t in range(N)]
   future=[F(0)]*N
   for t in range(N-2,-1,-1):future[t]=w[t+1]+decay*future[t+1]
   for day in range(nd):
    for ix,action in enumerate(actions):
     gain=F()
     for z,x in enumerate(action):
      if x:
       t=4*day+z*(1 if j==1 else 2)
       penalty=sum(w[t+1+k]*min(theta,x*decay**k)for k in range(min(N-t-1,h)))
       gain+=x*future[t]-penalty
     table[day,ix,q]=math.ceil(gain*Q)
  coeff[j]=table@a['eta'][:,0,:,j].astype('i8').T
  prices[j]=np.array([sum(x)*(2 if j==1 else 1)for x in actions],dtype='i8')
 def dual(price):
  value=np.zeros(p,'i8');spent=np.zeros(p,'i8');pick={}
  for j in [0,2]:
   v=coeff[j]-price*prices[j][None,:,None];ix=v.argmax(axis=1)
   value+=v.max(axis=1).sum(axis=0);spent+=prices[j][ix].sum(axis=0);pick[j]=ix
  inf=coeff[1][:,1:].max(axis=1)-6*price
  v=np.zeros((nd+3,p),'i8');r=np.zeros_like(v)
  for i in reversed(range(nd)):
   take=inf[i]+v[i+3]>v[i+1];v[i]=np.where(take,inf[i]+v[i+3],v[i+1]);r[i]=np.where(take,6+r[i+3],r[i+1])
  gain=int(value.sum())+int(v[0].sum())+price*R
  return gain,int(spent.sum())+int(r[0].sum())
 lo,hi=0,Q*4
 while lo<hi:
  mid=(lo+hi)//2
  if dual(mid)[1]>R:lo=mid+1
  else:hi=mid
 price=min((max(0,lo-1),lo),key=lambda t:dual(t)[0]);bound,usage=dual(price)
 # Independently accumulate the same bound forward over admissible
 # activation days, not via the suffix recursion used to locate price.
 acc=np.zeros(p,'i8');pre=[np.zeros(p,'i8')]*3
 for i in range(nd):
  for j in (0,2):
   acc+=np.maximum.reduce([v-w*price for v,w in zip(coeff[j][i],prices[j])])
  prev=np.maximum(pre[-1],pre[-3]+coeff[1][i,1:].max(axis=0)-price*6);pre.append(prev)
 assert int(acc.sum())+int(pre[-1].sum())+R*price==bound
 return constant-F(bound,Q),dict(price=price,scale=Q,total_gain_ceiling=bound,base=str(constant),usage=usage)
def cohort():
 import cohort437 as m
 from cohort437_verify import portfolio
 lo,e=relax437();p=d['patients'];constants=m.coefficients(d,a)
 print('daily-vertex lower bound',float(lo),flush=True)
 options=[];seen=set()
 def generate(u):
  tag=u.astype('i1').tobytes()
  if tag in seen:return
  seen.add(tag)
  v=m.option(d,a,constants,u)
  if v is not None and v['valid'].any():options.append(v)
 for entry in m.initial_options(d,a,constants):
  options.append(entry);seen.add(entry['u'].astype('i1').tobytes())
 prior=sorted((root/'runs').glob('P0437-large_*/cohort-plan.npz'))
 for file in prior:
  try:
   with np.load(file,allow_pickle=False)as w:
    for u in w['treatment']:
     if left()>100:generate(u)
  except (OSError,ValueError):pass
 best=None
 def commit():
  nonlocal options,best
  answer=m.allocate(d,options)
  if answer is None:return
  pick,value=answer
  if best is not None and best<=value:return
  ids,back=np.unique(pick,return_inverse=True)
  plans=np.array([options[i]['u']for i in ids],dtype='i1');assignment=back.astype('i2')
  hi,report=portfolio(d,a,plans,assignment)
  assert hi<=F(int(value),m.Z)and hi>=lo
  out=wd/'cohort-secondary.npz';tmp=wd/'cohort-secondary.tmp'
  with tmp.open('wb')as f:np.savez_compressed(f,treatment=plans,assignment=assignment)
  tmp.replace(out);best=value
  save(lo,hi,'Separable pharmacy-price relaxation over every daily action vertex with recovery dynamic programming and threshold losses. Original cohort437_verify.portfolio exact forward replay.',dict(**e,artifact=out.name,sha256=sha(out),resource=int(report['resource_used'])))
 commit()
 # Candidate pricing schedules. Enumerate bundles with front-loaded
 # visits in several available intensities, then make local mutations.
 rng=np.random.default_rng(437034);seq=[]
 for i in (0,6,12,18,24):
  for j in (0,6,12,18,24):
   for k in (0,3,5,7,8):
    if 44<=3*(i+j)+6*k<=151:seq.append((i,j,k))
 rng.shuffle(seq)
 for turn in range(2000):
  if left()<85:break
  if turn<len(seq):
   i,j,k=seq[turn];u=np.zeros((96,3),dtype='i1')
   for label,l in ((0,i),(2,j)):
    u[:4*l:4,label]=2;u[2:4*l:4,label]=1
   u[:12*k:12,1]=3
  else:
   v=options[int(rng.integers(len(options)))];u=v['u'].copy()
   for _ in range(int(rng.integers(1,5))):
    j=int(rng.choice([0,2,1]));day=int(rng.integers(24))
    if j!=1:
     u[4*day,j],u[4*day+2,j]=[(0,0),(2,0),(2,1),(1,2),(1,0)][int(rng.integers(5))]
    else:
     u[max(0,4*day-8):4*day+12,1]=0
     u[4*day+int(rng.integers(4)),1]=int(rng.integers(4))
  generate(u)
  if turn%100==99:
   commit()
   if len(options)>180:
    plan,_=m.allocate(d,options);keep=set(map(int,plan))
    options=[v for i,v in enumerate(options)if i in keep]
 if left()>25:commit()
 assert best is not None
if __name__=='__main__':
 cohort()

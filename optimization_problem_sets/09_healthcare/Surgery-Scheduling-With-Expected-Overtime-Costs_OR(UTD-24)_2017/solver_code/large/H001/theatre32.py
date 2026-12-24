"""P0181: joint assignment, order and appointment search guided by resource factors.
Every published plan is reconstructed on all duration scenarios and verified.
"""
import numpy as np,time,os,sys,math,json,hashlib
from pathlib import Path
try:
 from numba import njit
except ImportError:
 def njit(f):return f

@njit
def score(c,order,plan,D,st,rm,call,release,ends,scost,rcost,so,ro,sidle,ridle,wait,horizon,gamma):
 # Assignment code 2 * staff option + room option.
 S,N=D.shape
 s=np.empty(N,np.int64);r=np.empty(N,np.int64)
 ns=len(call);nr=len(rcost)
 active=np.zeros(ns,np.bool_);opened=np.zeros(nr,np.bool_)
 fixed=0.
 for i in range(N):
  h=st[i,c[i]//2];k=rm[i,c[i]%2]
  s[i]=h;r[i]=k
  if call[h] and not active[h]:fixed+=scost[h]
  if not opened[k]:fixed+=rcost[k]
  active[h]=True;opened[k]=True
 prev=np.zeros(ns);room=np.zeros(nr);sw=np.zeros(ns);rw=np.zeros(nr);loss=np.zeros(S)
 for j in range(S):
  prev[:]=0.;room[:]=0.;sw[:]=0.;rw[:]=0.
  for i in order:
   h=s[i];k=r[i];z=D[j,i];p=release[h]
   if gamma>0 and (prev[h]>0 or room[k]>0):p=max(p,plan[i])
   begin=max(p,prev[h],room[k])
   if gamma>0:
    loss[j]+=wait[i]*(begin-p);sw[h]+=z;rw[k]+=z
   prev[h]=room[k]=begin+z
  for h in range(ns):
   if call[h]:continue
   extra=max(0.,prev[h]-ends[h])
   loss[j]+=extra*so[h]
   if gamma>0:loss[j]+=max(0.,ends[h]-release[h]-sw[h]+extra)*sidle[h]
  for k in range(nr):
   if opened[k]:
    extra=max(0.,room[k]-horizon)
    loss[j]+=extra*ro[k]
    if gamma>0:loss[j]+=max(0.,horizon-rw[k]+extra)*ridle[k]
 if gamma==0:return fixed+loss.mean()
 rank=np.sort(loss)
 q=S*(1.-gamma);j=int(q)
 return fixed+(np.sum(rank[S-j:])+(q-j)*rank[S-j-1])/q

@njit
def anneal(seed,steps,C,O,P,temp,D,st,rm,call,release,ends,scost,rcost,so,ro,sidle,ridle,wait,horizon,gamma):
 np.random.seed(seed)
 c=C.copy();order=O.copy();plan=P.copy();N=len(c)
 value=score(c,order,plan,D,st,rm,call,release,ends,scost,rcost,so,ro,sidle,ridle,wait,horizon,gamma)
 best=value;bc=c.copy();bo=order.copy();bp=plan.copy()
 for it in range(steps):
  T=temp*math.exp(-6.*it/steps)
  i=np.random.randint(N);j=np.random.randint(N)
  a=c.copy();b=order.copy();p=plan.copy()
  k=np.random.randint(11 if gamma>0 else 10)
  if k<3:a[i]^=np.random.randint(1,4)
  elif k==3:
   bit=1<<np.random.randint(2)
   for h in range(7):
    f=np.random.randint(N)
    if (bit==1 and rm[i,c[i]%2]==rm[f,1-c[f]%2]) or (bit==2 and st[i,c[i]//2]==st[f,1-c[f]//2]):j=f;break
   a[i]^=bit;a[j]^=bit
  elif k==4:
   b[i],b[j]=b[j],b[i]
  elif k<9:
   q=b[i]
   if i<j:
    for h in range(i,j):b[h]=b[h+1]
   else:
    for h in range(i,j,-1):b[h]=b[h-1]
   b[j]=q
   if k==8:a[q]^=np.random.randint(1,4)
  elif k==9:
   b[i],b[j]=b[j],b[i];a[b[i]]=np.random.randint(4);a[b[j]]=np.random.randint(4)
  else:
   p[i]=min(horizon,max(0.,plan[i]+np.random.normal()*10.))
  candidate=score(a,b,p,D,st,rm,call,release,ends,scost,rcost,so,ro,sidle,ridle,wait,horizon,gamma)
  if candidate<value or np.random.random()<math.exp((value-candidate)/T):
   value=candidate;c=a;order=b;plan=p
   if value<best:best=value;bc=c.copy();bo=b.copy();bp=p.copy()
 return best,bc,bo,bp

def make(d,a,code,order,plan):
 from surgery181 import conflicts
 D=a['duration'];S,N=D.shape;idx=np.arange(N);risk='gamma'in d
 staff=a['staff'][idx,code//2];room=a['room'][idx,code%2]
 h=d['room_end'];reg=np.flatnonzero(~a['on_call']);on=np.flatnonzero(a['on_call'])
 sv=a['shift_start'][staff].copy()
 ls={};lr={};pred=[[]for _ in range(N)]
 step=np.empty(N,int);step[order]=idx
 for i in order:
  s=staff[i];r=room[i]
  if s in ls:pred[i].append(ls[s])
  if r in lr and lr[r] not in pred[i]:pred[i].append(lr[r])
  ls[s]=lr[r]=i
 index=idx[[bool(p)for p in pred]]
 if risk:sv[index]=np.maximum(sv[index],plan[index])
 # Earliest feasible recourse for each fixed precedence DAG.
 actual=np.broadcast_to(sv,(S,N)).copy()
 for i in order:
  for j in pred[i]:actual[:,i]=np.maximum(actual[:,i],actual[:,j]+D[:,j])
 ends=actual+D
 def overtime(groups,ids,limit):
  ot=np.zeros((S,len(ids)))
  for j,k in enumerate(ids):
   if k in groups:ot[:,j]=np.maximum(0.,ends[:,groups[k]]-limit[k])
  return ot
 so=overtime(ls,reg,a['shift_end']);ro=overtime(lr,np.arange(len(a['room_open'])),np.full(len(a['room_open']),h))
 pairs=conflicts(a);bits=np.zeros((len(pairs),2),np.int8)
 for k,(i,j)in enumerate(pairs):
  if staff[i]==staff[j] or room[i]==room[j]:bits[k,int(step[i]>step[j])]=1
 active=np.isin(on,staff).astype('i1');opened=np.isin(np.arange(len(a['room_open'])),room).astype('i1')
 out=dict(staff_choice=np.eye(2,dtype='i1')[code//2],room_choice=np.eye(2,dtype='i1')[code%2],staff_active=active,room_active=opened,directions=bits,start=actual,staff_over=so,room_over=ro)
 if risk:
  loss=(actual-sv)@a['wait_cost']
  for j,k in enumerate(reg):
   idle=a['shift_end'][k]-a['shift_start'][k]-D[:,staff==k].sum(1)+so[:,j]
   loss+=np.maximum(0.,idle)*a['staff_idle'][k]+so[:,j]*a['staff_ot'][k]
  for k in range(len(opened)):
   idle=h*opened[k]-D[:,room==k].sum(1)+ro[:,k]
   loss+=np.maximum(0.,idle)*a['room_idle'][k]+ro[:,k]*a['room_ot'][k]
  tau=np.partition(loss,int(S*d['gamma']))[int(S*d['gamma'])]
  out.update(planned=sv,tau=np.array([tau]),excess=np.maximum(0.,loss-tau))
 return out

def solve(n,d,a,out,deadline):
 assert n=='P0181-large'
 import surgery181
 model=surgery181
 risk='gamma'in d
 D=a['duration'];S,N=D.shape;h=d['room_end']
 assert (S,N)==(28001,20) and 0<=np.min(a['shift_start'])<=np.max(a['shift_start'])<=h
 root=Path(os.environ.get('OR_ROOT',Path(__file__).resolve().parent.parent));out=Path(out)
 rng=np.random.default_rng(3200+int(n[1:5]))
 args=[a[k]for k in ['staff','room','on_call','shift_start','shift_end','staff_open','room_open','staff_ot','room_ot']]
 args+=[a.get(k,np.zeros(N))for k in ['staff_idle','room_idle','wait_cost']]
 args.append(h)
 opt=d.get('gamma',0.)
 scoreargs=[D]+args+[opt]
 bank=[];best=None;optimum=math.inf
 def send(c,o,p):
  nonlocal best,optimum
  v=score(c,o,p,*scoreargs)
  if v<optimum-1.e-7:
   s=make(d,a,c,o,p)
   chk=model.verify(d,a,s)
   assert chk['passed'] and abs(chk['objective']-v)<1e-5,(chk,v)
   best=s;optimum=v
   print('full',v,'codes',c,flush=True)
  return v
 # Use the exact joint minimizer of the depth-relaxed model as a seed.
 # Every permutation inside depth 2+ is a legitimate acyclic refinement.
 import itertools
 for path in list((root/'runs').glob(n+'_*/assignment33.npz'))+[Path(__file__).parent/'inputs31'/n/'assignment33.npz']:
  if not path.is_file():continue
  with np.load(path,allow_pickle=False)as z:
   c=z['choice'].astype(np.int64);dep=z['depth'].astype(np.int64)
  assert c.shape==dep.shape==(N,) and set(dep)<=set(range(3)) and set(c)<=set(range(4))
  start=np.argsort(dep,kind='stable');late=start[dep[start]==2]
  seen=set()
  for tail in itertools.islice(itertools.permutations(late),48):
   o=start.copy()
   if len(tail):o[-len(tail):]=tail
   z=np.full(N,h,dtype=float)
   v=send(c,o,z)
   if round(v,5)not in seen:
    bank.append((c.copy(),o.copy(),z));seen.add(round(v,5))
  print('read depth-aware assignments',path.name,len(bank),flush=True)
  break
 options=list((root/'runs').glob(n+'_*/assignment31.npz'))
 options+=[Path(__file__).parent/'inputs31'/n/'assignment31.npz']
 for path in options:
  if path.is_file():
   with np.load(path,allow_pickle=False)as z:c=z['choice'].astype(np.int64)
   if c.shape==(N,)and np.all((c>=0)&(c<4)):
    bank.append((c.copy(),rng.permutation(N),np.full(N,h,dtype=float)))
    break
 for path in sorted((root/'runs').glob(n+'_*/solution.npz')):
  try:
   with np.load(path,allow_pickle=False)as z:s=dict(z)
   if not model.verify(d,a,s)['passed']:continue
   c=2*s['staff_choice'].argmax(1)+s['room_choice'].argmax(1)
   o=np.argsort(s['start'][0])
   p=np.full(N,h,dtype=float)
   if risk:
    k=s['planned']>90
    p[k]=s['planned'][k]
   c=c.astype(np.int64);o=o.astype(np.int64)
   send(c,o,p)
   bank.append((c,o,p))
  except (ValueError,KeyError,IndexError,AssertionError):continue
 def adjust(c,o,p):
  # For a fixed schedule, actual starts are coordinatewise monotone
  # maxima of affine planned starts. CVaR of the induced losses is convex.
  # A one-dimensional search on exact scenario scores is safe at kinks.
  q=p.copy();v=send(c,o,q)
  assigned=a['staff'][np.arange(N),c//2];rm=a['room'][np.arange(N),c%2]
  for sweep in range(2):
   used=set();active=[]
   for i in o:
    if ('s',assigned[i])in used or ('r',rm[i])in used:active.append(i)
    used.add(('s',assigned[i]));used.add(('r',rm[i]))
   for i in rng.permutation(active):
    if time.time()>=deadline-15:return q
    low=a['shift_start'][assigned[i]];hi=h;candidate=q[i]
    # Only a wait / idle tradeoff below horizon requires extra iterations.
    q[i]=h;upper=score(c,o,q,*scoreargs)
    q[i]=h-1.e-5;near=score(c,o,q,*scoreargs)
    if upper<=near:
     if upper<v:v=upper;candidate=h
    else:
     from scipy.optimize import minimize_scalar
     def one(x):q[i]=x;return score(c,o,q,*scoreargs)
     z=minimize_scalar(one,method='bounded',bounds=(low,h),options={'xatol':1.e-6,'maxiter':32})
     if z.fun<v:v=z.fun;candidate=z.x
    q[i]=candidate
   send(c,o,q)
  return q
 if not bank:bank.append((np.zeros(N,np.int64),rng.permutation(N),np.full(N,h,dtype=float)))
 allrank=np.argsort(D.sum(1))
 ranks=allrank[-int(.12*S):] if risk else allrank
 seeds=list(bank)
 epochs=0;stale=0
 while time.time()<deadline-15 and stale<3500:
  old=optimum
  c,o,p=seeds[epochs]if epochs<len(seeds) else bank[int(rng.integers(len(bank)))]
  if epochs>=len(seeds) and epochs%4==0:o=rng.permutation(N);p=np.full(N,h,dtype=float)
  if epochs%3==0:
   rows=rng.choice(ranks,size=28,replace=False);gam=0.
  else:
   rows=allrank[(np.arange(72)*S+rng.integers(0,S,size=72))//72];gam=opt
  args2=[D[rows]]+args+[gam]
  if risk and gam==0.:args2[-1]=1.e-12
  sc,c1,o1,p1=anneal(int(rng.integers(1<<30)),14000,c,o,p,[80.,26.,12.,40.][epochs%4],*args2)
  v=send(c1,o1,p1)
  if risk and v<=optimum+0.06 and (epochs<2 or old-optimum>1.e-6 or epochs%240==0):
   p1=adjust(c1,o1,p1)
  if v<optimum+max(8.,optimum*.02):
   if len(bank)>12:bank.pop(int(rng.integers(len(bank))))
   bank.append((c1,o1,p1))
  stale=0 if optimum<old-1.e-7 else stale+1
  epochs+=1
 if best is None:
  c,o,p=bank[0];send(c,o,p)
 return dict(solution=best,method='Factor-seeded joint assignment, resource sequence and appointment search with full scenario reconstruction')

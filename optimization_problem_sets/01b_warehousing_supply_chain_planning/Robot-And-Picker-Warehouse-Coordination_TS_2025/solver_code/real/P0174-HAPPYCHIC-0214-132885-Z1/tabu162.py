from opt import *
from encode import check
# Each operation is a service on one shelf for a single robot.
@njit
def score(pid,ops,job,count,rprev,start,occ,ends,crit,finish,mark):
 pt=np.zeros(P,np.int64);pr=np.zeros(P,np.int32)
 rt=np.zeros(R,np.int64)
 sums=0
 for s in range(1,S+1):
  k=pid[s];t=pt[k]+D[pr[k],s]
  for l in range(count[s]):
   b=ops[s,l]
   t=max(t,rt[b]+rprev[s,b])
   if mark:start[s,b]=t
   sums+=t
   t+=job[s,b]
   rt[b]=t
  pt[k]=t;pr[k]=s
  if mark:ends[s]=t
 m=0;sm=0
 for r in range(R):
  z=rt[r]+rprev[-1,r]
  m=max(m,z);sm+=z
  if mark:finish[r]=z
 if mark:
  crit[:]=0
  for i in range(R):
   if finish[i]==m:crit[-1,i]=1
  later=np.full(P,-1,np.int64)
  for s in range(S,0,-1):
   k=pid[s];q=later[k]
   v=0
   if q>0 and crit[q,ops[q,0]] and ends[s]+D[s,q]==start[q,ops[q,0]]:v=1
   for j in range(count[s]-1,-1,-1):
    b=ops[s,j];z=occ[s,b]
    if z==S+1:
     if finish[b]==m:v=1
    elif crit[z,b] and start[s,b]+job[s,b]+rprev[z,b]==start[z,b]:v=1
    crit[s,b]=v
    if j and v and start[s,b]>start[s,ops[s,j-1]]+job[s,ops[s,j-1]]:v=0
   later[k]=s
 return m,sm,sums
@njit
def shift(ops,s,a,b):
 tmp=ops[s,a]
 step=1 if b>a else -1
 for k in range(a,b,step):ops[s,k]=ops[s,k+step]
 ops[s,b]=tmp
@njit
def tabu(pid,ops,job,rounds,seed,strength):
 np.random.seed(seed)
 count=np.sum(ops>=0,axis=1);occ=np.zeros_like(ops);rprev=np.zeros_like(job);start=np.zeros_like(job)
 for b in range(R):
  prev=0
  for s in range(1,S+2):
   if s==S+1 or job[s,b]:
    occ[prev,b]=s;rprev[s,b]=D[prev,s];prev=s
 ends=np.zeros(S+2,np.int64);finish=np.zeros(R,np.int64);crit=np.zeros_like(job)
 hold=np.zeros((S+2,R+P),np.int64)
 rec=10**8;bp=pid.copy();bo=ops.copy();hits=0;last=0
 for k in range(rounds):
  m,sm,du=score(pid,ops,job,count,rprev,start,occ,ends,crit,finish,True)
  if m<rec:
   bp=pid.copy();bo=ops.copy();rec=m;last=k
  move=-1;best=1.e30;s0=0;a0=0;b0=0
  scramble=(k-last)%85>=77
  maxs=4 if scramble else 1
  off=np.random.randint(1,S+1)
  cap=0;budget=90 if scramble else 170
  for i in range(S):
   s=(off+i-1)%S+1
   c=count[s]
   if c==0:continue
   first=-1;end=-1
   for j in range(c):
    if crit[s,ops[s,j]]:
     if first<0:first=j
     end=j
   if first<0 and (not scramble or np.random.random()>.08):continue
   for trial in range(2):
    if trial==0 and first>0 and not scramble:continue
    if trial==1 and c<2:continue
    h=pid[s]
    for ii in range(P+5 if trial==0 else c*c):
     x=0;y=0
     if trial==0:
      if ii<P:
       if ii==h:continue
       x=ii;pid[s]=ii
      else:
       y=s+np.random.randint(-23,24)
       if y<=0 or y>S or pid[y]==h:continue
       x=pid[y];pid[s]=x;pid[y]=h
      tab=hold[s,R+x]>k
     else:
      x=ii//c;y=ii%c
      if x==y:continue
      if not scramble and not (x==first or x==end or y==first or y==end):continue
      tab=hold[s,ops[s,x]]>k
      shift(ops,s,x,y)
     cand,sm2,du2=score(pid,ops,job,count,rprev,start,occ,ends,crit,finish,False)
     if trial==0:
      pid[s]=h
      if y:pid[y]=x
     else:shift(ops,s,y,x)
     cap+=1
     if tab and cand>=rec:continue
     rank=cand+strength*((sm2-sm)/R+0.5*(du2-du)/1600)
     rank+=np.random.random()*(350 if scramble else 1.8)
     if cand<rec:rank-=50000
     if rank<best:
      best=rank;move=trial;s0=s;a0=x;b0=y
   if cap>=budget:break
  if move==-1:continue
  lock=k+np.random.randint(15,45)
  if move==0:
   hold[s0,R+pid[s0]]=lock
   if b0:hold[b0,R+pid[b0]]=lock;pid[b0]=pid[s0]
   pid[s0]=a0
  else:
   hold[s0,ops[s0,a0]]=lock
   if abs(a0-b0)==1:hold[s0,ops[s0,b0]]=lock
   shift(ops,s0,a0,b0)
  hits+=cap
 return rec,bp,bo,hits
def run(maxsec):
 t=time.time();base=W/'cp-142610.npz'
 g,pp,oo,dur,mode,ties=first(base)
 best=int(np.load(base)['objective'])
 for rep in range(90):
  rounds=2300 if rep==0 else 6600
  rec,pid,ops,hits=tabu(pp.copy(),oo.copy(),dur,rounds,162001+rep,(.25,.03,1.,.65,.14)[rep%5])
  print(rep,rec,hits,round(time.time()-t,2),flush=True)
  if rec<best:
   f=W/f'crit162-{rec}.npz'
   np.savez_compressed(f,g=g,pid=pid,served=ops,objective=rec,mode=mode,ties=ties)
   check(f);best=rec;pp=pid;oo=ops
  if rec==best and rep%2==1:pp=pid;oo=ops
  if time.time()-t>maxsec:break
if __name__=='__main__':run(int(sys.argv[1]))

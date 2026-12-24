from dispatch import *
@njit
def replay(pid,ops,job,start,end,finish,probe):
 pr=np.zeros(P,np.int64);rr=np.zeros(R,np.int64)
 pt=np.zeros(P,np.int64);rt=np.zeros(R,np.int64)
 for s in range(1,S+1):
  v=pid[s]
  t=pt[v]+D[pr[v],s]
  for i in range(22):
   b=ops[s,i]
   if b<0:break
   t=max(t,rt[b]+D[rr[b],s])
   start[s,b]=t
   t+=job[s,b];rr[b]=s;rt[b]=t
  pr[v]=s;pt[v]=t;end[s]=t
 m=0;tot=0
 for b in range(R):
  z=rt[b]+D[rr[b],-1];finish[b]=z
  m=max(m,z);tot+=z
 return m,tot
@njit
def solve(pid,ops,job,kmax,beta,temperature,rand):
 np.random.seed(rand);start=np.zeros_like(job);end=np.zeros(S+2,np.int64);finish=np.zeros(R,np.int64)
 last,total=replay(pid,ops,job,start,end,finish,0);rec=last
 bestp=pid.copy();besto=ops.copy()
 score=last+beta*total/R
 counts=(ops>=0).sum(1)
 nz=np.where(counts>=2)[0]
 changes=0
 for k in range(kmax):
  sw=np.random.randint(0,10);q=-1;orig=-1
  if sw<5:
   s=np.random.randint(1,S+1)
   orig=pid[s]
   if sw<3:
    tmp=np.random.randint(0,P)
    if orig==tmp:continue
    pid[s]=tmp
   else:
    q=s+np.random.randint(-16,17)
    if q<1 or q>S or pid[q]==orig:continue
    pid[s],pid[q]=pid[q],pid[s]
  else:
   s=nz[np.random.randint(len(nz))]
   j=np.random.randint(counts[s]);v=np.random.randint(counts[s]-1)
   if v>=j:v+=1
   if sw<9:v=(j+1)%counts[s]
   ops[s,j],ops[s,v]=ops[s,v],ops[s,j]
  m,tot=replay(pid,ops,job,start,end,finish,0)
  rate=m+beta*tot/R
  tt=temperature*0.02**(k/kmax)
  if rate<=score or np.random.random()<np.exp((score-rate)/tt):
   score=rate;changes+=1
   if m<rec:
    rec=m;bestp=pid.copy();besto=ops.copy()
  elif sw<5:
   if q>0:pid[s],pid[q]=pid[q],pid[s]
   else:pid[s]=orig
  else:ops[s,j],ops[s,v]=ops[s,v],ops[s,j]
 return rec,bestp,besto,changes
def first(f):
 f=np.load(f);g=f['g']
 b,t,i,e,u,pid,ops,rank,beg,dur,fin=calc(g,f['mode'],f['ties'])
 if 'pid'in f:pid,ops=f['pid'],f['served']
 else:print('baseline',b,i,'unlimited pickers',calc(g,f['mode'],f['ties'],True)[0])
 return g,pid,ops,dur,f['mode'],f['ties']
if __name__=='__main__':
 st=time.time()
 for k in range(24):
  if time.time()>st+320:break
  f=min(W.glob('anneal-*.npz'))if k%3==0 else min(W.glob('opt-*.npz'))
  g,pid,ops,dur,mode,ties=first(f)
  t=time.time()
  rec,bp,bo,cnt=solve(pid.copy(),ops.copy(),dur,460000,[.12,.75,.45][k%3],[160,270,75,350][k%4],1544+k)
  print(k,f.name,rec,cnt,round(time.time()-t,2),flush=True)
  dest=W/f'opt-{rec}.npz'
  if not dest.exists():np.savez_compressed(dest,g=g,pid=bp,served=bo,objective=rec,mode=mode,ties=ties)

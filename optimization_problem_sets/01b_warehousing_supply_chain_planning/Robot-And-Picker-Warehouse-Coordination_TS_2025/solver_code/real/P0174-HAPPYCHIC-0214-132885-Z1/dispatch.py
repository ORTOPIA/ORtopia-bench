from base import *
@njit(cache=True)
def calc(g,mode,ties,nowait=False):
 # Duration per job and reverse lower bound.
 dur=np.zeros((S+2,R),np.int64);seen=np.zeros((R,U),np.uint8)
 for i in range(N):
  r=g[i]
  for z in range(nn[i]):
   k=pool[i,z]
   if not seen[r,k]:dur[sku[k],r]+=H;seen[r,k]=1
 rr=np.full(R,S+1,np.int64);rt=np.zeros(R,np.int64)
 tail=np.zeros_like(dur)
 for s in range(S,0,-1):
  for r in range(R):
   if dur[s,r]:
    tail[s,r]=D[s,rr[r]]+rt[r]
    rt[r]=tail[s,r]+dur[s,r];rr[r]=s
 intrinsic=0
 for r in range(R):intrinsic=max(intrinsic,rt[r]+D[0,rr[r]])
 # Forward shelf traversal.
 pAt=np.zeros(P,np.int64);pTime=np.zeros(P,np.int64)
 rAt=np.zeros(R,np.int64);rTime=np.zeros(R,np.int64)
 served=np.full_like(dur,-1);which=np.zeros(S+2,np.int64)
 arrival=np.empty(R,np.int64);avail=np.empty(P,np.int64)
 rank=np.zeros_like(dur);start=np.zeros_like(dur)
 job=np.empty(R,np.int64);err=0;totalwait=0;peak=0
 for s in range(1,S+1):
  m=0;release=10**9
  for r in range(R):
   if dur[s,r]:
    arrival[r]=rTime[r]+D[rAt[r],s];job[m]=r;m+=1
    release=min(release,arrival[r])
  if m==0:continue
  ep=10**9;pp=-1
  for a in range(P):
   v=pTime[a]+D[pAt[a],s];avail[a]=v
   if v<ep:ep=v;pp=a
  if mode[0]>0:
   target=max(ep,release+mode[1]);v=-(1<<60)
   for a in range(P):
    if avail[a]<=target:
     # Choose a recently available picker and retain the earliest one for a different line.
     score=avail[a]*mode[0]+pAt[a]*mode[2]+ties[s,R+a]
     if score>v:v=score;pp=a
  if nowait:ep=0
  else:ep=avail[pp]
  t=ep;which[s]=pp
  for k in range(m):
   lo=1<<59
   for l in range(k,m):lo=min(lo,arrival[job[l]])
   t=max(t,lo);best=-(1<<61);who=-1
   for l in range(k,m):
    r=job[l]
    if arrival[r]>t+mode[3]:continue
    score=mode[4]*tail[s,r]-mode[5]*arrival[r]-mode[6]*dur[s,r]+ties[s,r]
    if score>best:best=score;who=l
   r=job[who];job[k],job[who]=job[who],job[k]
   t=max(t,arrival[r])
   served[s,k]=r;rank[s,r]=k+1;start[s,r]=t
   totalwait+=t-arrival[r];peak=max(peak,t+dur[s,r]+tail[s,r])
   t+=dur[s,r];rTime[r]=t;rAt[r]=s
  pTime[pp]=t;pAt[pp]=s
  err+=max(0,ep-release)
  if ep<release:err+=release-ep
 finish=np.empty(R,np.int64)
 for r in range(R):finish[r]=rTime[r]+D[rAt[r],S+1]
 return finish.max(),finish.sum(),intrinsic,err,totalwait,which,served,rank,start,dur,finish
def save(f,g,mode,ties):
 z=calc(g,mode,ties)
 np.savez_compressed(f,g=g,mode=mode,ties=ties,objective=z[0],finish=z[-1])
def config():
 return np.array([[0,0,0,0,0,1,0],[1,0,0,0,0,1,0],[1,0,0,0,1,0,0],[1,0,0,0,1,0,100],[1,0,0,0,1,0,1],[1,0,0,0,1,10,0],[1,0,-120,0,1,0,0],[1,0,120,0,1,0,0],[1,0,0,0,0,1,100],[1,0,0,0,0,-1,0],[1,0,0,0,0,0,1],[1,0,0,0,-1,0,0],[1,0,1000,50,1,0,0],[1,0,-1000,50,1,0,100],[1,0,1000,0,0,0,0]],dtype=np.int64)
if __name__=='__main__':
 g=seed(ini['batches']);z=np.zeros((S+2,R+P),np.int64)
 for i,m in enumerate(config()):print(i,calc(g,m,z)[:5],calc(g,m,z,True)[0])
 st=time.time()
 for t in range(2500):u=calc(g,config()[t%8],z)
 print(time.time()-st)

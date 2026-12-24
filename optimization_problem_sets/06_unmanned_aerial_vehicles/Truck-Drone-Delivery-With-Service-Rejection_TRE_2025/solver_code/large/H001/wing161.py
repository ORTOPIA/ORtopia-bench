from up160 import *
from scipy.sparse.csgraph import shortest_path
import math
@njit
def append(q,count,x,y,a,b,m,ids,road,fly,due,fee,pen):
 # Positions in ids: 0 source, 1..n customers, n+1 sink. Two ground intermediates permitted.
 i=ids[x];j=ids[y];n=len(ids)-2
 bit=0;travel=0.;last=i;cash=0.;delta=0.;k=0;out=0.;air=0.
 if m:
  w=ids[m];out=fly[i,w];air=out+fly[w,j];cash=.43*air-pen[w]
  bit=1<<(m-1)
  if a:
   ta=road[i,ids[a]]
   h=out+fly[w,ids[a]]
   if h<=ta and h<=air:return count
   if b:
    h=out+fly[w,ids[b]]
    if h<=ta+road[ids[a],ids[b]] and h<=air:return count
  if fee[w]>0.:
   k+=1
 for pos in (a,b,y):
  if pos==0:continue
  w=ids[pos];travel+=road[last,w];last=w
  if pos<=n:bit|=1<<(pos-1)
  cash-=pen[w]
 if count==len(q):return count
 q[count,0]=y;q[count,1]=bit;q[count,2]=max(travel,air)
 q[count,3]=cash+.81*travel
 q[count,4]=a;q[count,5]=b;q[count,6]=m
 h=0;last=i;t=0.
 if m:
  q[count,7]=out-due[ids[m]];q[count,8]=fee[ids[m]];h=1
 for pos in (a,b,y):
  if pos==0:continue
  w=ids[pos];t+=road[last,w];last=w
  if pos==y:t=max(t,air)
  q[count,7+h*2]=t-due[w];q[count,8+h*2]=fee[w];h+=1
 for rr in range(h,4):q[count,7+rr*2]=0.;q[count,8+rr*2]=0.
 return count+1
@njit
def legset(ids,road,fly,due,fee,pen,permit,span,budget,reach):
 n=len(ids)-2
 q=np.empty((max(2400,(n+2)**3*20),15),np.float64)
 count=0;starts=np.zeros(n+2,np.int32)
 for x in range(n+1):
  starts[x]=count
  i=ids[x]
  for y in range(n+1,0,-1):
   if x==y:continue
   j=ids[y]
   if road[i,j]>budget:continue
   count=append(q,count,x,y,0,0,0,ids,road,fly,due,fee,pen)
   for m in range(1,n+1):
    if m==x or m==y or not permit[ids[m]] or fly[i,ids[m]]+fly[ids[m],j]>2.75:continue
    count=append(q,count,x,y,0,0,m,ids,road,fly,due,fee,pen)
    if span<2:continue
    for a in range(1,n+1):
     if a==x or a==y or a==m:continue
     sa=road[i,ids[a]];ab=road[ids[a],j]
     if sa+ab<=budget and sa+ab<=reach:count=append(q,count,x,y,a,0,m,ids,road,fly,due,fee,pen)
     if span<3 or sa>reach:continue
     for b in range(1,n+1):
      if b==x or b==y or b==m or b==a:continue
      tot=sa+road[ids[a],ids[b]]+road[ids[b],j]
      if tot<=budget and tot<=reach:count=append(q,count,x,y,a,b,m,ids,road,fly,due,fee,pen)
 starts[n+1]=count
 return q[:count],starts
@njit
def tailrow(row,x):
 # Prefix sums of late charges at a shifted schedule.
 i=0;j=len(row)
 while i<j:
  k=(i+j)//2
  if row[k,0]<x:i=k+1
  else:j=k
 if i:return row[i-1,1]*x-row[i-1,2]
 return 0.
@njit
def dp(ids,q,starts,t0,t1,row,pace,prize,load,left,base,last,slack,maxnodes,allsets):
 n=len(ids)-2;full=1<<n
 # A label represents departure with the drone and truck together. Drop dominated labels.
 head=np.full((full,n+1),-1,np.int32)
 ts=np.empty(maxnodes);cs=np.empty(maxnodes);nxt=np.empty(maxnodes,np.int32)
 parent=np.empty(maxnodes,np.int32);step=np.empty(maxnodes,np.int32)
 head[0,0]=0;ts[0]=t0;cs[0]=0.;nxt[0]=-1;parent[0]=-1;step[0]=-1
 count=1;expansions=0
 gains=np.full(full,1.e9);take=np.zeros((full,2),np.int32)
 best=base;goal=0;credit=tailrow(row,0.)
 rem=np.zeros(full);mass=np.zeros(full)
 for j in range(1,n+1):
  bit=1<<(j-1)
  for k in range(bit):rem[bit+k]=rem[k]+prize[ids[j]];mass[bit+k]=mass[k]+load[ids[j]]
 for mask in range(full):
  if mass[mask]>left:continue
  for x in range(n+1):
   h=head[mask,x]
   while h!=-1:
    t=ts[h];c=cs[h];current=h;h=nxt[h]
    if t+pace[x]>min(t1+slack,t1+490.-last)+1.e-9:continue
    if not allsets and c+.81*pace[x]-rem[full-1-mask]+tailrow(row,t+pace[x]-t1)-credit>=best-1.e-8:continue
    expansions+=1
    for r in range(starts[x],starts[x+1]):
     added=int(q[r,1])
     if added&mask:continue
     sel=mask|added;y=int(q[r,0]);at=t+q[r,2]
     if at+pace[y]>min(t1+slack,t1+490.-last)+1.e-9 or mass[sel]>left:continue
     cost=c+q[r,3]
     for k in range(7,15,2):cost+=q[r,k+1]*max(0.,t+q[r,k])
     if y==n+1:
      score=cost+tailrow(row,at-t1)-credit
      if score<gains[sel]-1.e-8:
       gains[sel]=score;take[sel,0]=current;take[sel,1]=r
       if score<best-1.e-7:best=score;goal=sel
      continue
     if not allsets and cost+.81*pace[y]-rem[full-1-sel]+tailrow(row,at+pace[y]-t1)-credit>=best-1.e-7:continue
     j=head[sel,y];pr=-1;bad=False
     while j!=-1:
      if ts[j]<=at+1.e-9 and cs[j]<=cost+1.e-8:
       bad=True;break
      if ts[j]>=at-1.e-9 and cs[j]>=cost-1.e-8:
       if pr==-1:head[sel,y]=nxt[j]
       else:nxt[pr]=nxt[j]
      else:pr=j
      j=nxt[j]
     if bad:continue
     if count>=maxnodes:return best,goal,gains,take,parent[:count],step[:count],expansions
     ts[count]=at;cs[count]=cost;parent[count]=current;step[count]=r
     nxt[count]=head[sel,y];head[sel,y]=count;count+=1
 return best,goal,gains,take,parent[:count],step[:count],expansions
def describe(D,z,k,l,r):
 p=D['paths'][k];flight=D['modes'][k]
 road,fly,load,due,fee,pen=[D[h]for h in ('road','fly','demand','due','fee','pen')]
 clock=z[K*D['stride']:K*D['stride']+N+2]
 last=clock[p[-2]]+road[p[-2],-1]
 for i,(m,t)in flight.items():
  if t==N+1:last=max(last,clock[m]+fly[m,t])
 x=p[l];y=p[r];t0=clock[x];t1=last if y==N+1 else clock[y]
 old=list(p[l+1:r])+[flight[i][0]for i in p[l:r]if i in flight]
 used=load[p].sum()+sum(load[m]for m,t in flight.values())
 left=int(1215-used+load[old].sum())
 tail=np.array([*p[r+1:-1],*[flight[i][0]for i in p[r:]if i in flight]],dtype=int)
 d0=due[tail]-clock[tail];order=np.argsort(d0)
 row=np.column_stack([d0[order],fee[tail][order].cumsum(),(d0*fee[tail])[order].cumsum()])
 base=.81*road[p[l:r],p[l+1:r+1]].sum()+sum(.43*(fly[i,flight[i][0]]+fly[flight[i][0],flight[i][1]])for i in p[l:r]if i in flight)
 base+=sum(fee[j]*max(0.,clock[j]-due[j])-pen[j]for j in old+[y])
 return (k,l,r,x,y,t0,t1,row,old,base,last,left)
def idle(p,f):
 idx={x:i for i,x in enumerate(p)}
 forbidden={i for x,(m,y)in f.items()for i in range(idx[x]+1,idx[y])}
 return [j for j in range(len(p)) if j not in forbidden]
def unpack(out,sel):
 ids,q,(best,goal,gains,take,parent,step,expansions)=out
 state,r=take[sel];legs=[r]
 while state:legs.append(step[state]);state=parent[state]
 path=[ids[0]];f={}
 for r in reversed(legs):
  x=path[-1];y,a,b,m=q[r,[0,4,5,6]].astype(int)
  if m:f[x]=(ids[m],ids[y])
  if a:path.append(ids[a])
  if b:path.append(ids[b])
  path.append(ids[y])
 return np.asarray(path),f
def splice(D,desc,out,sel):
 k,l,r=desc[:3];p=D['paths'][k];f=D['modes'][k]
 path,flight=unpack(out,sel)
 D['modes'][k]={i:w for i,w in f.items()if i not in set(p[l:r])}
 D['modes'][k].update(flight)
 D['paths'][k]=np.r_[p[:l],path,p[r+1:]]
def prepare(D):
 D['permit']=np.r_[False,source.a['permit']&(source.a['demand']<=5),False]
 D['dist']=shortest_path(D['road'],method='FW',directed=True)
 return D
def program(D,desc,pool,span=2,slack=6.,maxnodes=130000,allsets=False,reach=11.):
 k,l,r,x,y,t0,t1,row,old,base,last,left=desc
 ids=np.array([x,*pool,y],np.int32)
 road,fly,load,due,fee,pen,permit=[D[h]for h in ('road','fly','demand','due','fee','pen','permit')]
 q,starts=legset(ids,road,fly,due,fee,pen,permit,span,t1-t0+slack,reach)
 return ids,q,dp(ids,q,starts,t0,t1,row,D['dist'][ids,y],pen,load,left,base,last,slack,maxnodes,allsets)
def save(D,z,val,name):
 check=verify(d,source.a,{'decisions':z})
 assert check['passed'] and abs(check['objective']-val)<1.e-5
 np.savez_compressed(name+'.npz',decisions=z)
 raw=P(name+'.npz').read_bytes()
 P(name+'.json').write_text(json.dumps({'npz_base64':base64.b64encode(raw).decode()},separators=(',',':')))
 print('saved',name,check,'sha',hashlib.sha256(P(name+'.json').read_bytes()).hexdigest(),flush=True)
def extend(D,z,desc,m,rng,noise=1.):
 k,l,r,x,y,t0,t1,row,old,base,last,left=desc
 road,fly,fee,due,pen=[D[h]for h in ('road','fly','fee','due','pen')]
 p=D['paths'][k][l:r+1]
 misses=np.flatnonzero(z[-N:]>.5)+1
 score=road[misses[:,None],p].min(1)
 gain=pen[misses]-fee[misses]*np.maximum(0,t0+score*.5-due[misses])
 merit=score-.125*gain+rng.gumbel(size=len(score))*noise
 extra=misses[np.argsort(merit)[:max(0,m-len(old))]]
 return [*old,*extra]
def improve(path,out='wing161',seconds=100,seed=1611):
 rng=np.random.default_rng(int(seed))
 D=prepare(start(path));val,z=encode(D,D['modes']);first=val
 now=time.time();states=0;pieces=0;edits=0;lastsaved=val
 for it in range(40):
  width=[5,6,4,5,7,4][it%6];limit=[11,12,11,12,13,11][it%6]
  trials=[]
  for k in rng.permutation(K):
   p=D['paths'][k];all0=idle(p,D['modes'][k])
   for l in all0[:-1]:
    rr=[j for j in all0 if l<j<=l+width]
    if not rr:continue
    r=rr[-1];trials.append((k,l,r))
  rng.shuffle(trials)
  for k,l,r in trials:
   if time.time()>now+float(seconds):break
   p=D['paths'][k];all0=idle(p,D['modes'][k])
   if l not in all0 or r not in all0:continue
   desc=describe(D,z,k,l,r)
   if len(desc[8])>limit:continue
   pool=extend(D,z,desc,limit,rng,.35+(it%4)*.48)
   J=program(D,desc,pool,2+(it%3!=0),6.5,150000,False,10.5)
   best,sel,_,_,parent,_,n=J[2];states+=n;pieces+=1
   if best<desc[9]-1.e-5:
    splice(D,desc,J,sel)
    new,y=encode(D,D['modes']);gain=desc[9]-best
    assert abs(val-new-gain)<1.e-5,(val,new,gain)
    val,z=new,y;edits+=1
    print('move',it,k,l,r,round(gain,5),val,'sec',round(time.time()-now,2),flush=True)
    if lastsaved-val>.05:save(D,z,val,out);lastsaved=val
  print('pass',it,'windows',pieces,'states',states,'edits',edits,'value',val,'elapsed',round(time.time()-now,2),flush=True)
  if time.time()>now+float(seconds):break
 if val<first-1.e-6:save(D,z,val,out)
if __name__=='__main__':improve(*sys.argv[1:])

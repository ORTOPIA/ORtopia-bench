from start163 import *
@njit(cache=True)
def score(x,m,D,q,e,l,h):
 if not m:return 0,-1
 load=0;mandatory=120
 prev=0
 for i in range(m):
  k=x[i];load+=q[k];mandatory+=D[prev,k];prev=k
 mandatory+=D[prev,0]
 if load>40:return 10**7,-1
 best=10**7;loc=-1;left=0
 for cut in range(m):
  extra=0
  if cut:
   a=x[cut-1];b=x[cut]
   left+=q[a]
   if left>20:break
   extra=D[a,0]+D[0,b]-D[a,b]
   if load<=20 and extra>=0:continue
  if load-left>20 or mandatory+extra>=best:continue
  now=0;prev=0;bill=mandatory+extra
  for i in range(m):
   if i==cut:now+=extra
   u=x[i];now+=D[prev,u];prev=u
   aa=e[u]-now;bb=l[u]-now
   if bb<0:bill-=bb;bb=0
   if aa<0:aa=0
   # increment of the L1 isotonic regression cost = max(old maximum - bb, 0)
   if i>0 and h[0]>bb:
    bill+=h[0]-bb
   if i>0 and h[0]>bb:
    t=0
    while t*2+1<i:
     j=t*2+1
     if j+1<i and h[j+1]>h[j]:j+=1
     if h[j]<=bb:break
     h[t]=h[j];t=j
    h[t]=bb
   t=i
   while t>0:
    p=(t-1)//2
    if h[p]>=aa:break
    h[t]=h[p];t=p
   h[t]=aa
   now+=60
   if bill>=best:break
  if bill<best:best=bill;loc=cut
 return best,loc
@njit(cache=True)
def explore(mat,lens,D,q,e,l,rng,moves,temp,finish,cap):
 np.random.seed(rng)
 h=np.empty(90,np.int64);cost=np.zeros(8,np.int64)
 for k in range(8):cost[k]=score(mat[k],lens[k],D,q,e,l,h)[0]
 val=cost.sum();best=val;keep=mat.copy();cnt=lens.copy()
 X=np.zeros(88,np.int32);Y=X.copy();p=X.copy()
 alive=0;track=np.zeros((1200,25),np.int32);it=0
 for rep in range(moves):
  if rep%2000==0:temperature=finish+(temp-finish)*math.exp(-3.9*rep/moves)
  a=np.random.randint(8);b=(a+np.random.randint(1,8))%8
  n1=lens[a];n2=lens[b]
  if n1<1:continue
  mode=np.random.randint(100);s=np.random.randint(n1);t=np.random.randint(n2+1)
  if mode<66 and n2 and rep%3 and abs(e[mat[a,s]]-e[mat[b,min(t,n2-1)]])>320:continue
  if mode<75:
   z=1 if mode<54 else min(n1-s,np.random.randint(2,5))
   w=0 if mode<30 or (mode>=54 and rep%2) else min(n2-t,1 if mode<54 else np.random.randint(1,5))
   l1=n1-z+w;l2=n2-w+z
   for j in range(s):X[j]=mat[a,j]
   for j in range(w):X[s+j]=mat[b,t+j]
   for j in range(s+z,n1):X[j-z+w]=mat[a,j]
   for j in range(t):Y[j]=mat[b,j]
   for j in range(z):Y[t+j]=mat[a,s+j]
   for j in range(t+w,n2):Y[j-w+z]=mat[b,j]
  elif mode<90:
   l1=s+n2-t;l2=t+n1-s
   for j in range(s):X[j]=mat[a,j]
   for j in range(t,n2):X[s+j-t]=mat[b,j]
   for j in range(t):Y[j]=mat[b,j]
   for j in range(s,n1):Y[t+j-s]=mat[a,j]
  else:
   l1=n1;l2=n2
   if n1<2:continue
   t=np.random.randint(n1)
   if t==s:continue
   for j in range(n1):X[j]=mat[a,j]
   for j in range(n2):Y[j]=mat[b,j]
   X[t],X[s]=X[s],X[t]
  if not l1 or not l2 or l1>=24 or l2>=24:continue
  m,pos=score(X,l1,D,q,e,l,h)
  if m>=cost[a]+cost[b]+400:continue
  u,pos2=score(Y,l2,D,q,e,l,h)
  d=m+u-cost[a]-cost[b]
  if d>0 and d>240:continue
  if d>0 and np.random.random()>=math.exp(-d/temperature):continue
  for j in range(l1):mat[a,j]=X[j]
  for j in range(l2):mat[b,j]=Y[j]
  lens[a]=l1;lens[b]=l2;val+=d;cost[a]=m;cost[b]=u;alive+=1
  if val<best:best=val;keep[:]=mat;cnt[:]=lens
  if val<=best+cap and it+2<len(track) and (d<0 or (d==0 and alive%13==0)):
   for j in range(l1):track[it,j]=X[j]
   for j in range(l2):track[it+1,j]=Y[j]
   it+=2
 return best,keep,cnt,alive,track[:it]
def unpack(row):
 items=tuple(int(k) for k in row if k);m=len(items)
 v,p=score(np.array(items,dtype=np.int32),m,D,q,e,l,np.empty(90,np.int64))
 z=items if not p else items[:p]+(0,)+items[p:]
 assert tour(z)[0]==v,(m,p,tour(z)[0],v,z)
 return z
def run(limit):
 start=time.monotonic();rng=np.random.default_rng(73494163)
 for epoch in range(4000):
  row=rng.choice(np.arange(1,n+1),int(rng.integers(2,15)),replace=False)
  if q[row].sum()<=20:unpack(row)
  elif q[row].sum()<39 and any(q[row[:j]].sum()<=20 and q[row[j:]].sum()<=20 for j in range(1,len(row))):unpack(row)
 print('route agree',flush=True)
 resume=sorted(P('.').glob('sa163-*.strict'))
 origin=read(resume[0].with_suffix('.json') if resume else 'seed.json')
 best=sol(origin)['decisions']['objective'];elite=[origin]
 stock={}
 for i in range(480):
  if time.monotonic()-start>=limit:break
  mat=np.zeros((8,90),np.int32);lens=np.zeros(8,np.int32)
  for k,z in enumerate(origin if i%4 else elite[rng.integers(len(elite))]):
   t=[x for x in z if x]
   mat[k,:len(t)]=t;lens[k]=len(t)
  tmp=float(rng.choice([2.2,3.5,5.,8.,12.,15.,19.,22.]))
  val,hit,L,a,out=explore(mat,lens,D,q,e,l,int(rng.integers(2**30)),int(rng.integers(400000,1450000)),tmp,.09,82)
  routes=[unpack(row[:t])for row,t in zip(hit,L)]
  if val<best:
   assert replay(routes,'sa163-'+str(val))==val
   best=val;origin=routes
  if val<=best+14 and len(elite)<70:elite.append(routes)
  for line in out:
   key=tuple(int(k)for k in line if k)
   if key not in stock:stock[key]=unpack(line)
  if i<7 or i%6==0:print('cycle',i,tmp,a,val,best,len(stock),round(time.monotonic()-start,2),flush=True)
  if i%6==0:
   P('hist163.tmp').write_text(json.dumps(list(stock.values())));P('hist163.tmp').replace('hist163.json')
 print('end',best,flush=True)
if __name__=='__main__':run(float(sys.argv[1]))

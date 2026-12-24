from stocks174 import *
@njit
def batch(orders,qty,v,ro,po,seq,env,work,T0,T1,steps,seed,rack,sku,ids,offset,supply,items,amt,params,cap):
 np.random.seed(seed)
 own=np.zeros(I,np.int32);cons=np.zeros((R,3),np.int32)
 for i in range(I):
  for r in range(R):
   if orders[r,i]:own[i]=r;cons[r]+=params[i]
 val,z,_,_=evaluate(v,ro,po,seq,work,env)
 best=val;obj=z;st=work[5].copy()
 br=ro.copy();bp=po.copy();bs=seq.copy();bv=v.copy();bq=qty.copy();bo=own.copy()
 a=ro.copy();b=po.copy();c=seq.copy();g=v.copy()
 active=np.zeros((2,64),np.int32)
 empty=supply.copy()
 for r in range(R):empty-=qty[r]
 accept=0;tests=0
 for it in range(steps):
  i=np.random.randint(I);j=np.random.randint(I)
  r=own[i];s=own[j];swap=np.random.random()<.30
  if r==s or (not swap and cons[r,0]<=1):continue
  legal=True
  for k in range(3):
   shift=params[i,k]-(params[j,k] if swap else 0)
   if cons[s,k]+shift>cap[k] or cons[r,k]-shift>cap[k]:legal=False
  if not legal:continue
  # Reassign complete batches. If new visits are necessary, insert once in
  # both operation chains, allowing all the other orders to retain their picks.
  logs=0;diff=0;dq=0
  for ix in range(2 if swap else 1):
   o=j if ix else i
   u=s if ix else r
   t=r if ix else s
   for col in range(6):
    product=items[o,col]
    if product<0:break
    q=amt[o,col]
    if ix==1:
     for y in range(6):
      if items[i,y]==product:q-=amt[i,y]
    elif swap:
     for y in range(6):
      if items[j,y]==product:q-=amt[j,y]
    if q<=0:continue
    while q>0:
     value=-1.e8;src=-1;dst=-1;trans=0
     for m in range(offset[product],offset[product+1]):
      l=ids[m]
      if qty[u,l]==0:continue
      for h in range(offset[product],offset[product+1]):
       e=ids[h]
       x=min(q,qty[u,l])
       if e!=l:x=min(x,empty[e])
       if not x:continue
       gain=float(int(qty[u,l]==x)-int(qty[t,e]==0))
       score0=gain*1.7 + 0.8*int(qty[u,l]==x and g[rack[l],u]==H) - 1.8*int(g[rack[e],t]==0) + .18*x + np.random.random()*1.3
       if score0>value:value=score0;src=l;dst=e;trans=x
     assert src!=-1
     q-=trans
     if qty[u,src]==trans:
      adjust(g,a,b,c,rack[src],u,-1,st,env);dq-=1
     if qty[t,dst]==0:
      adjust(g,a,b,c,rack[dst],t,1,st,env);dq+=1
     qty[u,src]-=trans;qty[t,dst]+=trans
     empty[src]+=trans;empty[dst]-=trans
     active[0,logs]=src+K*u;active[1,logs]=dst+K*t
     active[0,logs]+=trans*K*R;logs+=1
  cost,ms,_,_=evaluate(g,a,b,c,work,env)
  tests+=1
  temp=T0*(T1/T0)**(it/steps)
  if ms<100000 and (cost+.042*dq<=val or np.random.random()<math.exp(min(0.,(val-cost-.042*dq)/temp))):
   val=cost;z=ms;accept+=1
   st[:]=work[5];ro[:]=a;po[:]=b;seq[:]=c;v[:]=g
   own[i]=s
   if swap:own[j]=r
   for k in range(3):
    shift=params[i,k]-(params[j,k] if swap else 0)
    cons[s,k]+=shift;cons[r,k]-=shift
   if z<obj or (z==obj and val<best):
    best=val;obj=z;br[:]=a;bp[:]=b;bs[:]=c;bv[:]=g;bq[:]=qty;bo[:]=own
  else:
   for h in range(logs):
    sm=active[0,h];sn=active[1,h];q=sm//(K*R);src=sm%K;dst=sn%K
    qty[(sm//K)%R,src]+=q;qty[sn//K,dst]-=q
    empty[src]-=q;empty[dst]+=q
   a[:]=ro;b[:]=po;c[:]=seq;g[:]=v
 fin=np.zeros_like(orders)
 for i in range(I):fin[bo[i],i]=1
 return best,obj,bq,bv,br,bp,bs,fin,accept,tests
def solve(duration=480):
 start=time.monotonic()
 orders,qty,v,ro,po,seq=unpack(here/'stocks161.npz')
 work=blank();ids=np.argsort(sku);offset=np.r_[0,np.bincount(sku).cumsum()]
 supply=stock[rack,sku].astype(np.int32)
 items=np.full((I,6),-1,np.int32);amt=np.zeros_like(items)
 for i in range(I):
  t=np.flatnonzero(dem[i]);items[i,:len(t)]=t;amt[i,:len(t)]=dem[i,t]
 params=np.array([np.ones(I),dem@a['weight'],dem@a['volume']],dtype=np.int32).T.copy()
 cap=np.array([53,2788,1885],np.int32)
 val,z,_,_=evaluate(v,ro,po,seq,work,env);saved=z
 print('base',val,z,flush=True)
 for k in range(200):
  temp=[.3,.2,.5,.8,.35,.6,.12][k%7]
  c,t,Q,V,X,Y,Sq,O,ak,tests=batch(orders.copy(),qty.copy(),v.copy(),ro.copy(),po.copy(),seq.copy(),env,work,temp,.014,105000,162174+k,rack,sku,ids,offset,supply,items,amt,params,cap)
  assert np.all(Q>=0)and np.all(Q.sum(0)<=supply)and np.array_equal(O@dem,np.array([np.bincount(sku,weights=row,minlength=U)for row in Q]))
  if t<z or (t==z and c<val):val=c;z=t;orders=O;qty=Q;v=V;ro=X;po=Y;seq=Sq
  if k%2==1:
   active=np.flatnonzero(seq[:,0]);hinges=np.flatnonzero(seq[:,0]>=2);near=active[np.argsort(dp[:,active],axis=1)[:,1:30]]
   c,t,X,Y,Sq,_,_=search(v,ro.copy(),po.copy(),seq.copy(),env,work,177000+k,temp,.008,57000,near,hinges)
   if t<z or (t==z and c<val):val=c;z=t;ro=X;po=Y;seq=Sq
  if k%4==2:
   c,t,Q,V,X,Y,Sq,_,_,_=reshuffle(qty.copy(),v.copy(),ro.copy(),po.copy(),seq.copy(),work,env,temp,.007,120000,180002+k,rack,sku,ids,offset,supply)
   if t<z or (t==z and c<val):val=c;z=t;qty=Q;v=V;ro=X;po=Y;seq=Sq
  print(k,z,round(val,2),ak,tests,round(time.monotonic()-start,2),flush=True)
  if z<saved:
   key='order162-'+str(z)
   assert encode((orders,qty,v,ro,po,seq),key)==z
   strict(key);saved=z
  if time.monotonic()-start>duration:break
if __name__=='__main__':solve(680)

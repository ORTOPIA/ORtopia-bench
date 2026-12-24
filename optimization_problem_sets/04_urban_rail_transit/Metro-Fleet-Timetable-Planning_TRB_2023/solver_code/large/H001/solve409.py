from frozen101 import *
import base64
import metro409 as m
pid='P0409';d,a=load(pid);t0=time.perf_counter()
assert F(str(d['fleet_weight']))*d['fleet_price']==F(7,4) and d['service_weight']==1
raw=(folder(pid)/'gpt-codex.json').read_bytes()
assert sha(raw)=='b5b27a81055b2f4553afedb6ee5de6ec8cdde846c4d872ab2a7b7e6513cf4628'
with np.load(io.BytesIO(base64.b64decode(json.loads(raw)['npz_base64'])),allow_pickle=False) as z:sol=dict(z)
assert sol['arc'].dtype==bool and sol['allocation'].dtype.kind in 'iu'
assert np.array_equal(sol['deviation'],np.rint(sol['deviation']))
report=m.verify(d,a,sol);assert report['passed']
allocation=sol['allocation'];vans=int(allocation.sum());dev=int(sol['deviation'].sum());inc=4*dev+7*vans
def one(l):
 h=int(a['headway'][l]);r=int(a['ride'][l]);e=int(a['access'][l]);u=int(a['turn'][l]);dur=r+min(2*e,u)
 T=d['period'];G=a['target'][l];total=int(G.sum())*2
 assert h>=2 and np.all(G>=0) and T*len(G)==d['service_end']
 # For any larger stock the v-back separation follows from repeated 2-back headways.
 out=[total*4]
 for nv in range(1,2*((dur+h-1)//h)+1):
  trips=[]
  for t,g in enumerate(G):
   for j in range(2*g):
    start=max(e,T*t,trips[-2]+h if len(trips)>=2 else 0,trips[-nv]+dur if len(trips)>=nv else 0)
    if start>=T*(t+1):break
    trips.append(start)
  # Absolute deviation and total service count have even parity by depot balance.
  out.append(4*(total-2*(len(trips)//2))+nv*7)
 return out
mm=[one(l)for l in range(len(a['ride']))]
cap=int(a['depot_capacity'].sum());v=[0]*(cap+1)
for line in mm:
 v=[min(v[t-k]+u for k,u in enumerate(line) if k<=t)for t in range(cap+1)]
assert v[-1]==inc
# Check original linear constraints exactly (including a deterministic reconstruction of depot stocks).
off=0
for l in range(len(mm)):
 A,b,sense,c,ty,ub,E=m.line_model(d,a,l)
 used=sol['arc'][off:off+E];off+=E
 src,dst,start,end,_=m.arcs(d,a,l)[:,used];stock=[]
 for depot in range(2):
  out=np.bincount(start[src==4+depot],minlength=d['horizon']+1);back=np.bincount(end[dst==4+depot],minlength=d['horizon']+1)
  stock.append(allocation[l,depot]+np.cumsum(back-out))
 x=np.r_[used,allocation[l],np.concatenate(stock),sol['deviation'][l].ravel()]
 assert np.all((x>=0)&(x<=ub))
 err=A@x-b
 assert np.all(err[sense==b'=']==0) and np.all(err[sense==b'<']<=0)
assert off==len(sol['arc'])
(folder(pid)/'relaxation.json').write_text(json.dumps(mm),encoding='utf8')
save(pid,d,a,sol,dict(method='Per-line earliest-departure envelope, even service parity and pooled allocation dynamic program',proved=True,exact_optimum=str(F(inc,4)),lower=inc/4,upper=inc/4,decision_origin='Codex original frozen candidate',candidate_sha256=sha(raw),fleet=vans,service_deviation=dev,dp_rows=len(mm),runtime=time.perf_counter()-t0))

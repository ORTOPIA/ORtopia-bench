import json
from pathlib import Path
x=json.loads(Path('input.json').read_bytes());p=x['Psi'];f=x['feeder']
def cost(a,i):return (a['F']+a['J']*p)*i
def market(m):
 road=m['road'];air=m['air'];orders=m['orders'];best={}
 for i in air['grid']:
  assert 360%i==0
  w=360//i
  st={(0,0):(0,0)}
  for o in orders:
   u=min(o['U'],o['C'] or o['U'])
   edges=[]
   for a,delay,da,dr in [(road,0,0,1),(air,w,1,0)]:
    tm=a['t']+delay;price=u-o['v']*tm-o['r']*a['u']
    if price>=0 and tm<=o['D']:
     edges.append((da,dr,price-a['c']-x['W']*delay+p*(1+da)))
   for t in range(o['q']):
    new={(n,r):(score,code*3) for (n,r),(score,code) in st.items()}
    for (n,r),(score,code) in st.items():
     for da,dr,gain in edges:
      if n+da>air['J']*i or r+dr>road['J']*road['grid'][-1]:continue
      key=n+da,r+dr
      if key not in new or new[key][0]<score+gain:new[key]=(score+gain,code*3+2*da+dr)
    st=new
  for (a,r),(score,code) in st.items():
   j=next(y for y in road['grid'] if road['J']*y>=r)
   val=score-cost(road,j)-cost(air,i)
   if a not in best or val>best[a][0]:
    best[a]=val,j,i,r,code
 return best
curves=[market(m) for m in x['markets']]
def solve(wait_free=False):
 st={0:(0,[])}
 for table in curves:
  new={}
  for q,(s,plan) in st.items():
   for k,(v,j,i,r,code) in table.items():
    n=q+k
    if n not in new or s+v>new[n][0]:new[n]=s+v,plan+[[j,i,r,k,code]]
  st=new
 opt,y,a=max((s-cost(f,y),y,n) for n,(s,plan) in st.items() for y in f['grid'] if n<=f['J']*y)
 plan=st[a][1];allocation=[]
 for m,(j,i,r,k,code) in zip(x['markets'],plan):
  alloc=[]
  for o in reversed(m['orders']):
   counts=[0,0,0]
   for _ in range(o['q']):code,t=divmod(code,3);counts[t]+=1
   alloc.append(counts)
  assert code==0
  allocation.append(dict(road=j,air=i,loads=[r,k],flow=alloc[::-1]))
 free=max((s-p*n,n) for n,(s,_) in st.items())
 return dict(value=opt,feeder=y,air_units=a,markets=allocation,relax_unlimited_zero_feeder_cost=free,curve={str(n):b[0] for n,b in st.items()})
z=solve();print(z['value'],z['feeder'],z['air_units'],[u['loads'] for u in z['markets']],z['relax_unlimited_zero_feeder_cost'])
Path('solution.json').write_text(json.dumps(z,indent=2)+'\n')

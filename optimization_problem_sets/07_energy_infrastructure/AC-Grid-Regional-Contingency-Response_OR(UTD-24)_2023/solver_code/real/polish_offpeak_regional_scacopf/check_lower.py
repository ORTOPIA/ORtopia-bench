from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'polish_offpeak_regional_scacopf'
ANSWER=PROJECT/'solutions'/'real'/'polish_offpeak_regional_scacopf'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0439'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
"""Standalone P0439 lower certificate checker. No optimizer imports or calls."""
from fractions import Fraction as F
from pathlib import Path as P
import sys,math
from collections import defaultdict,Counter
sys.path.insert(0,str(P(__file__).resolve().parent.parent))
read=rd
def save(n,d):P(n).write_text(json.dumps(d,indent=2))

pid='P0439';i,s,m,c=INPUT,RESULT,PROJECT/'mathematical_model.tex',PROJECT/'feasibility_checker/empirical.py'
x=json.loads(i.read_text(),parse_float=F)
assert x['base_weight']==x['contingency_weight']==F(1,2)
assert x['penalty_width_native'][:2]==[2,50] and x['penalty_slopes']==[1000,5000,1000000]
N=x['buses'];E=x['branches'];U=x['units'];events=x['events']
n,k=len(N),len(events);assert (n,len(E),len(U),k)==(2746,3307,431,3689)
sites=defaultdict(list);adj=defaultdict(set)
for u in U:sites[u[1]].append(u)
for j,e in enumerate(E):adj[e[1]].add(j);adj[e[2]].add(j)
def fee(z):
 return 500*min(z,2)+2500*min(50,max(0,z-2))+500000*max(0,z-52)
def pair(h,hv):return sorted([hv*N[h][8]**2,hv*N[h][9]**2])
def val(h,pos,a):return N[h][pos]+pair(h,a)[0]
seen=set();island_total=F(0)
for h0,j,u,wp,wq,wv in rd(HERE/'islands.json'):
 assert events[h0]==['branch',j] and adj[u]=={j} and (h0,u) not in seen
 seen.add((h0,u))
 def dist(col,a,raw):
  l,r=pair(u,a)
  return max(0,N[u][col]+l-sum(e[raw+1] for e in sites[u]),sum(e[raw] for e in sites[u])-N[u][col]-r)
 p=dist(2,N[u][4],4);q=dist(3,-N[u][5],6)
 assert F(wp)==p and F(wq)==q and F(wv)==F(fee(p)+fee(q),k)
 island_total+=F(wv)
for h0,j,group,wp,wq,wv in rd(HERE/'multi-islands.json')['contributions']:
 assert events[h0]==['branch',j] and len(set(group))==len(group)>1
 ids=set()
 for u in group:
  assert (h0,u) not in seen
  seen.add((h0,u));ids.update(adj[u])
 ids.discard(j);gsh={u:N[u][4] for u in group};bsh={u:-N[u][5] for u in group};loss=F(0)
 for t in ids:
  _,a,b,tx,r,z,bc,tap,phi,mag,*_=E[t]
  assert a in group and b in group and r>=0 and tap>0
  if z<0:loss+=F(100*z,r*r+z*z)*(F(N[a][9],tap)+N[b][9])**2
  bsh[a]-=F(50*bc,tap**2)+100*mag;bsh[b]-=50*bc
 pp=sum(val(u,2,gsh[u])-sum(e[5] for e in sites[u]) for u in group)
 qq=sum(val(u,3,bsh[u])-sum(e[7] for e in sites[u]) for u in group)+loss
 assert pp==F(wp) and qq==F(wq)
 l=len(group);assert F(wv)==F(l,k)*(fee(F(max(0,pp),l))+fee(F(max(0,qq),l)))
 island_total+=F(wv)
proof=HERE/'dual.json'
d=proof.parent;cert=read(proof)
assert cert['input']==sha(i) and cert['model']==sha(m) and cert['dual_file']==sha(d/'multipliers.json')
assert F(cert['from_islands'])==island_total and cert['walks_digest']==sha(d/'walks.json')
walks=read(d/'walks.json');raw=read(d/'multipliers.json')
def dual(name):return [F(t,raw['denominator']) for t in raw[name]]
w=[max(0,z) for z in dual('cycle')]
if 'bank_sha' in cert:
 assert cert['bank_sha']==sha(d/'separation.json')
 bank=read(d/'separation.json')
else:
 anchor=read(d/'anchors.json');bank=[[z,{str(j):anchor[j] for j in range(n)}] for z in range(len(walks))]
assert len(w)==2*len(bank)
coeff=[ [F(0)]*4 for _ in E]
for j,(ix,mult) in enumerate(bank):
 loop=walks[ix];size=len(loop);assert size>=3
 factor=F(346,100) if size==3 else F(2) if size==4 else F(math.floor(1000*(F(628,100*size)+F(2,3)*F(314,100*size)**3)),1000)
 if size==3:assert factor**2<12
 elif size>4:assert factor<=2*(F(314,100*size)+F(1,3)*F(314,100*size)**3)
 pm,mo=w[2*j:2*j+2];wt=(pm+mo)/10**12
 for r,(u,v,e) in enumerate(loop):
  a,b=E[e][1:3];assert {a,b}=={u,v} and E[e][8]==0 and v==loop[(r+1)%size][0]
  au,bi=mult[str(a)];av,bj=mult[str(b)]
  alpha=au*av+bi*bj;beta=bi*av-au*bj
  sign=(pm-mo)*factor*(1 if a==u else -1)/10**12
  coeff[e][0]-=wt*(au*au+bi*bi);coeff[e][1]-=wt*(av*av+bj*bj)
  coeff[e][2]+=2*alpha*wt+beta*sign;coeff[e][3]+=-2*beta*wt+alpha*sign
p,q=[[min(500,max(-500,z)) for z in dual(key)] for key in ('P','Q')]
result=sum(p[j]*a[2]+q[j]*a[3] for j,a in enumerate(N))
for row in U:
 b=row[1];pts=row[9]
 assert len(pts)<=2 and pts[0][0]==row[4] and pts[-1][0]==row[5]
 result+=min(cost-p[b]*power for power,cost in pts)-max(q[b]*row[6],q[b]*row[7])
diag=[p[h]*r[4]-q[h]*r[5] for h,r in enumerate(N)]
scale=10**10
def root(y):return F(math.isqrt(math.floor(y*scale**2))+1,scale) if y else 0
def norm(a,b):return root(a*a+b*b)
for j,(e,terms) in enumerate(zip(E,zip(*(dual(tag) for tag in ('from','to','fo','fq','go','gq'))))):
 _,a,b,tx,r,z,h,t,phi,M,L,_=e
 ba,bb,fo,fq,go,gq=terms
 mx=norm(fo,fq)+norm(go,gq);shrink=F(500,mx) if mx>500 else 1
 fo,fq,go,gq=[F(int(y*shrink*scale),scale) for y in (fo,fq,go,gq)]
 u=norm(fo,fq);v=norm(go,gq)
 assert u+v<=500 and u**2>=fo**2+fq**2 and v**2>=go**2+gq**2
 pa=p[a]+fo;qa=q[a]+fq;pb=p[b]+go;qb=q[b]+gq
 G=F(100*r,r*r+z*z);X=F(100*z,r*r+z*z)
 f,g,C,S=coeff[j]
 limit=0 if tx else F(L,2)
 result-=(L-limit)*(u+v)
 f+=(pa*G+qa*(X-50*h))/t**2-qa*M*100-limit*u
 g+=pb*G+qb*(X-50*h)-limit*v
 C-=((pa+pb)*G+(qa+qb)*X)/t
 S+=((pa-pb)*X+(qb-qa)*G)/t
 f-=ba;g-=bb
 rad=root((f-g)**2+C*C+S*S)
 shift=F(math.ceil((rad-f-g)*scale/2),scale)
 assert min(f,g)+shift>=0 and 4*(f+shift)*(g+shift)>=C*C+S*S
 diag[a]+=ba-shift;diag[b]+=bb-shift
result+=sum(pair(h,y)[0] for h,y in enumerate(diag))
assert result==F(cert['base_lower']) and result+island_total==F(cert['exact_lower'])
assert result+island_total==F(rd(RESULT)['benchmark']['lower_bound'])
out=dict(input=sha(i),model=sha(m),witness=sha(proof),certificate=str(proof.resolve()),exact_lower=str(result+island_total),generator_cost_points=len(U),verified_soc=len(E),island_scope=len(seen),walk_pairs=len(bank),island_value=float(island_total),base_value=float(result),passed=True)
save('lower-verification.json',out);print('verified',float(result+island_total),proof)

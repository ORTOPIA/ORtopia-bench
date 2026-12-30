from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0470-SP-Clock-Optimal'
ANSWER=PROJECT/'solutions'/'real'/'P0470-SP-Clock-Optimal'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0470'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

BASE=DATA
def pin(pid):
 need(pid==PID,'identifier')
 return dict(input_path=str(INPUT),input_sha=sha(INPUT),decision_path=str(RESULT))
"""Full printed algebraic checker. Input may be arbitrary sparse arcs and scenario clocks.
An unused pair uses the shared 0 -> n+1 arc; no route/subtour restrictions added.
"""

def network(d):
 n=d['n'];end=n+1;I=list(range(end+1));D=set(d['eligible']);A=[(i,j)for i in I[:-1] for j in I[1:] if i!=j]
 def fly(i,j):return F(60*d['flight_mm'][i][j%end],10**6*d['flight_kmh'])
 def drive(s,i,j):return F(60*d['truck_m'][i][j%end],1000*d['speeds_kmh'][s][i][j%end])
 return end,I,D,A,fly,drive
def expand(d,x):
 end,I,D,A,fly,drive=network(d);ld=d['delivery_g'];first=[];second=[]
 for route in x['pairs']:
  p=[0,*route['truck'],end];y=set();h=[];z=[];w=[0]*len(I);e=w.copy()
  for r in route['sorties']:
   a,b,k=r['launch_idx'],r['rejoin_idx'],r['customers']
   y.update(range(a,b));z+=k;i=p[a];w[i]=sum(ld[j]for j in k)
   for j in k:
    h.append([i,j]);w[j]=w[i]-ld[j];e[j]=e[i]+fly(i,j)+d['air_min'];i=j
   h.append([i,p[b]])
  first.append(dict(x=[[p[i],p[i+1]]for i in range(len(p)-1)if i not in y],y=[[p[i],p[i+1]]for i in sorted(y)],hat=h,z=z,w=w,e=e,u=int(len(p)>2 or bool(h))))
 for s,waits in enumerate(x['waits_min']):
  phi=[0]*len(I);rows=[]
  for route,wait in zip(x['pairs'],waits):
   p=[0,*route['truck'],end];t=[0]*len(I);th=t.copy();om=t.copy()
   launch={r['launch_idx']:r for r in route['sorties']};land={r['rejoin_idx']for r in route['sorties']}
   for a,(i,j)in enumerate(zip(p,p[1:])):
    om[i]=F(wait[a]);phi[i]=t[i];r=t[i]+d['truck_min']*(i>0)
    if a in land:r=max(r,th[i])+d['retrieve_min']
    if a in launch:
     r+=d['launch_min'];q=i;h=r
     for v in launch[a]['customers']:
      th[v]=phi[v]=h+fly(q,v);h=th[v]+d['air_min'];q=v
     v=p[launch[a]['rejoin_idx']];th[v]=h+fly(q,v)
    t[j]=r+om[i]+drive(s,i,j)
   depart=[t[i]+d['truck_min']*(0<i<end)for i in I]
   rows.append(dict(omega=om,tau=t,hat_tau=th,bar=list(map(max,depart,th)),gamma=[int(a>=b)for a,b in zip(depart,th)],depot=max(0,max(t[end],th[end])-d['window_min'][0][1])))
  minus=[max(0,l-phi[i])for i,(l,h)in enumerate(d['window_min'])]+[0];plus=[max(0,phi[i]-h)for i,(l,h)in enumerate(d['window_min'])]+[0]
  second.append(dict(phi=phi,minus=minus,plus=plus,alpha=[int(a>0)for a in minus],beta=[int(a>0)for a in plus],pairs=rows))
 return dict(first=first,second=second)
def literal(d,x):
 end,I,D,A,fly,drive=network(d);C=I[1:-1];K=d['K'];M=d['M'];B=d['battery_min'];demand=d['delivery_g']
 need(len(x['first'])==K and len(x['second'])==len(d['speeds_kmh']) and d['late_depot']>d['late']>d['early'],'dimensions / Table 3')
 def arr(row,name,hi=None,binary=False):
  v=list(map(F,row[name]));need(len(v)==len(I) and all(q>=0 and (hi is None or q<=hi) and (not binary or q in(0,1))for q in v),name+' domain')
  return v
 def col(g,j):return sum((i,j)in g for i in I)
 def out(g,i):return sum((i,j)in g for j in I)
 arcs=[];det=F(0);pen=F(0)
 for r in x['first']:
  X,Y,H=[set(map(tuple,r[k]))for k in ('x','y','hat')];z=set(r['z']);u=r['u']
  need(u in(0,1)and X|Y|H<=set(A) and z<=D and sum(map(len,[X,Y,H,z]))==sum(len(r[k])for k in ('x','y','hat','z')),'binary domain')
  w=arr(r,'w',d['payload_g']);e=arr(r,'e',B)
  t=[col(X,i)+col(Y,i)for i in I];a=[out(Y,i)for i in I];b=[col(Y,i)for i in I];p=[sum((i,j)in H for j in D)for i in I];q=[sum((j,i)in H for j in D)for i in I]
  need(out(X,0)+a[0]==t[end]==out(X,0)+out(H,0)==col(X,end)+col(H,end)==1,'Eq2')
  for i in C:
   need(t[i]==out(X,i)+a[i] and col(X,i)+col(H,i)==out(X,i)+out(H,i),'Eq3')
   need(2*(i in z)<=col(H,i)+out(H,i),'Eq4')
   need(out(H,i)-(i in z)<=a[i]and col(H,i)-(i in z)<=b[i],'Eq6')
  need(sum(t[i]for i in C)+len(z)<=d['n']*u and sum(demand[i]*(t[i]+(i in z))for i in C)<=d['truck_g'],'Eq8/10')
  for i in I[:-1]:need(e[i]<=B*(2-a[i]-p[i]),'Eq12a')
  for i,j in A:
   h=int((i,j)in H)
   if j in D:
    red=M*(2-h-(j in z))
    need(abs(w[j]-w[i]+demand[j])<=red,'Eq11a')
    need(abs(e[j]-e[i]-fly(i,j)-d['air_min'])<=red,'Eq12b')
   if i in D:
    need(w[i]<=M*(2-b[j]-h),'Eq11b')
    need(e[i]+fly(i,j)-M*(2-h-b[j])<=B,'Eq12c')
   det+=F(d['truck_cost_km']*d['truck_m'][i][j%end],1000)*(((i,j)in X)+((i,j)in Y))+d['flight_cost_min']*h*fly(i,j)
  det+=d['deployment']*u+d['flight_cost_min']*len(z)*d['air_min'];arcs.append((X,Y,H,z,t,a,b,p,q))
 for i in C:
  need(sum(t[i]+(i in z)for _,_,_,z,t,*_ in arcs)==1,'Eq5')
  need(sum(out(g[2],i)for g in arcs)<=1 and sum(col(g[2],i)for g in arcs)<=1,'Eq7')
 sl=d['launch_min'];sr=d['retrieve_min'];L=d['window_min'][0][1]
 for s,sc in enumerate(x['second']):
  phi,minus,plus=[arr(sc,k)for k in ('phi','minus','plus')];al,be=[arr(sc,k,1,True)for k in ('alpha','beta')]
  need(len(sc['pairs'])==K,'second stage dimensions')
  for i in C:
   l,h=d['window_min'][i];f=phi[i];u,v=al[i],be[i]
   need(f-l<=M*(1-u) and minus[i]<=M*u and l-f<=minus[i]<=l-f+M*(1-u),'Eq19a-c')
   need(h-f<=M*(1-v) and plus[i]<=M*v and f-h<=plus[i]<=f-h+M*(1-v) and u+v<=1,'Eq19d-g')
   pen+=minus[i]*d['early']+plus[i]*d['late']
  for (X,Y,H,z,t,a,b,p,q),r in zip(arcs,sc['pairs']):
   tau,hat,bar,wt=[arr(r,k)for k in ('tau','hat_tau','bar','omega')];gm=arr(r,'gamma',1,True)
   for i,j in A:
    h=int((i,j)in H);l=int((i,j)in X)+int((i,j)in Y);service=d['truck_min']*bool(i)
    if i in D:need(abs(hat[j]-phi[i]-d['air_min']-fly(i,j))<=M*(2-h-(i in z)),'Eq14')
    if j in D:
     need(abs(hat[j]-bar[i]-sr-sl-fly(i,j))<=M*(3-a[i]-h-q[i]),'Eq15a')
     need(abs(hat[j]-phi[i]-service-sl-fly(i,j))<=M*(2-a[i]-h+q[i]),'Eq15b')
    delay=tau[j]-sl*p[i]-wt[i]-drive(s,i,j)
    need(abs(delay-bar[i]-sr)<=M*(2-l-q[i])and abs(delay-phi[i]-service)<=M*(1-l+q[i]),'Eq16')
   for i in C:
    if i in D:need(abs(phi[i]-hat[i])<=M*(1-(i in z)),'Eq17a')
    need(abs(phi[i]-tau[i])<=M*(1-t[i]),'Eq17b')
    tr=tau[i]+d['truck_min'];v=gm[i]
    need(hat[i]-tr<=M*(1-v)and hat[i]<=bar[i]<=hat[i]+M*v and tr<=bar[i]<=tr+M*(1-v),'Eq20')
   ret=F(r['depot']);need(ret>=max(0,hat[end]-L-M*(1-q[end]),tau[end]-L-M*(1-sum((i,end)in X or(i,end)in Y for i in C))),'Eq18')
   pen+=ret*d['late_depot']
 score=det+pen/len(x['second'])
 return dict(objective=float(score),exact=str(score),literal_rows='(2)–(8),(10)–(12),(14)–(21), all arcs, active and inactive rows')



from math import dist



pid='P0470'

def check(d,x):return literal(d,x)

def physical(d,x):
 need(set(x)=={'pairs','waits_min'},'explicit waits and pairs')
 n=d['n'];K=d['K'];paths=x['pairs'];orders=x['waits_min'];S=d['speeds_kmh'];xy=d['xy_m']
 need(len(paths)==K and len(orders)==len(S) and all(len(z)==K for z in orders),'fleet / scenarios')
 need(d['late_depot']>d['late']>d['early']>0,'Table 3')
 for i,t in enumerate(xy):
  for j,q in enumerate(xy):
   need(d['truck_m'][i][j]==sum(abs(a-b)for a,b in zip(t,q)) and d['flight_mm'][i][j]==round(1000*dist(t,q)),'metric')
 def fly(i,j):return F(60*d['flight_mm'][i][j],10**6*d['flight_kmh'])
 def drive(k,i,j):return F(60*d['truck_m'][i][j],1000*S[k][i][j])if i!=j else F(0)
 counts=[];base=0;routes=[];battery=[]
 for p in paths:
  t=[0,*p['truck'],0];air=p['sorties']
  loads=list(p['truck']);launch={};recovery={};last=0
  for z in air:
   a,b=z['launch_idx'],z['rejoin_idx'];u=z['customers']
   need(type(a)==type(b)==int and last<=a<b<len(t) and u and set(u)<=set(d['eligible']),'sortie / sequential use')
   last=b;loads.extend(u);need(sum(d['delivery_g'][i] for i in u)<=d['payload_g'],'Eq11')
   arc=[t[a],*u,t[b]];dur=sum(fly(i,j)for i,j in zip(arc,arc[1:]))+d['air_min']*len(u)
   need(dur<=d['battery_min'],'Eq12');base+=dur*d['flight_cost_min'];battery.append(float(dur))
   launch[a]=(b,u);recovery[b]=a
  need(sum(d['delivery_g'][i]for i in loads)<=d['truck_g'],'Eq10')
  need(all(type(i)==int and 1<=i<=n for i in loads),'customer index')
  counts.extend(loads);base+=d['deployment']*bool(loads)+F(sum(d['truck_m'][i][j]for i,j in zip(t,t[1:]))*d['truck_cost_km'],1000)
  routes.append((t,launch,recovery))
 need(sorted(counts)==list(range(1,n+1)),'Eq5')
 cost=F(0);lmax=d['window_min'][0][1];latest=0;known=[]
 for k,waits in enumerate(orders):
  start={};back=[]
  for (t,launch,rec),w in zip(routes,waits):
   w=list(map(F,w));need(len(w)==len(t)-1 and min(w)>=0,'explicit omega')
   eta=F(0);returns={}
   for a,(i,j)in enumerate(zip(t,t[1:])):
    if i:start[i]=eta
    ready=eta+d['truck_min']*bool(i)
    if a in rec:ready=max(ready,returns[a])+d['retrieve_min']
    if a in launch:
     b,u=launch[a];ready+=d['launch_min'];prev=i;h=ready
     for z in u:
      start[z]=h+fly(prev,z);h=start[z]+d['air_min'];prev=z
     returns[b]=h+fly(prev,t[b])
    eta=ready+w[a]+drive(k,i,j)
   rt=max(eta,returns.get(len(t)-1,0))
   cost+=d['late_depot']*max(0,rt-lmax);latest=max(latest,rt)
   back.append(float(rt))
  need(set(start)==set(range(1,n+1)),'Eq17')
  for i,time in start.items():
   l,h=d['window_min'][i];cost+=d['early']*max(0,l-time)+d['late']*max(0,time-h)
  known.append(back)
 # The compressed arc/clock witness extends by zero on unused arcs and free arrivals.
 # Check big-M slack for every inactive equality, including flow, load and battery rows.
 need(4*max(latest,lmax,d['truck_g'],d['battery_min'])<d['M'],'inactive M envelope')
 score=base+cost/len(S)
 return dict(objective=float(score),exact=str(score),deterministic=str(base),expected_penalty=str(cost/len(S)),served=n,scenarios=len(S),paired_vehicles=K,sorties=len(battery),flight_minutes=battery,latest_return_min=float(latest),depot_deadline=lmax)

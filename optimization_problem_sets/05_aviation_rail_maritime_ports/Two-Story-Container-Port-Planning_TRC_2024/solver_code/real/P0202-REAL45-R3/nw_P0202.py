from solve_network import *
def solve():
 I=x['ships'];J=range(len(I));W=range(len(x['scenarios']));B=range(len(x['berths']));z=x['z'];H=x['H']
 assert all(F(p)*len(W)==1 for p in x['probability'])
 # The yard component is independent. For each fixed dedication, shared
 # inventory can be minimized pointwise, respecting *both* finite bounds.
 m=model();m.Params.OutputFlag=0
 choices={};cost={};occ={}
 for i,s in enumerate(I):
  for d in range(s['min_yard'],x['yard_blocks']+1):
   if any(l<z*(d-1) or abs(l-z*d)>x['M'] for l in s['L']):continue
   k=i,d;choices[k]=m.addVar(vtype=G.BINARY)
   cost[k]=d*F(x['dedicated_cost'])
   for w in W:
    l=s['L'][w];u=s['U'][w];b=max(0,l-z*d);occ[i,d,w]=d*z+b
    cost[k]+=(F(x['dLE'])*(l-b)+F(x['dLS'])*b+F(x['dU'])*u+F(x['shared_cost'])*b/z)/len(W)
 for i in J:m.addConstr(q(v for (j,d),v in choices.items() if i==j)==1)
 for w in W:m.addConstr(q(v*occ[i,d,w] for (i,d),v in choices.items())<=x['yard_blocks']*z)
 m.setObjective(q(v*float(cost[k]) for k,v in choices.items()));m.optimize();assert m.Status==G.OPTIMAL
 D={i:d for (i,d),v in choices.items() if v.X>.5};C=sum(cost[k] for k in D.items())
 m.dispose()
 def start(i,w):return I[i]['af'] if w<0 else max(I[i]['af'],I[i]['recovery'][w])
 def end(i,p,t):return t+len(I[i]['profiles'][p])-1
 def serial(w):
  a={};e=0
  for i in sorted(J,key=lambda i:I[i]['bf'] if w<0 else start(i,w)):
   t=max(e+1,start(i,w));a[i]=(0,t);e=end(i,0,t)
  return a
 def publish(plan,color,lower):
  cost=C;dec={};arr={}
  for i,s in enumerate(I):
   d=D[i];p,t=plan[-1][i];e=end(i,p,t);psi=max(0,s['ae']-t);chi=max(0,e-s['be']);cost+=s['penalty']*(psi+chi)
   rec={};dec[s['id']]=dict(berth=x['berths'][color[i]],dedicated=d,base=dict(profile_index=p,start=t,finish=e,psi=psi,chi=chi),scenarios=rec)
   for w in W:
    l=s['L'][w];pi=int(l>=z*d);a,b=plan[w][i];r=end(i,a,b);rho=max(0,r-e)
    rec[x['scenarios'][w]]=dict(profile_index=a,start=b,finish=r,pi=pi,tau=d*pi,shared=str(F(max(0,l-z*d),z)),rho=rho)
    cost+=F(s['penalty']*rho,len(W))
  for w,sched in plan.items():
   Q=defaultdict(list)
   for i,(p,t) in sched.items():
    assert t>=start(i,w) and end(i,p,t)<=(I[i]['bf'] if w<0 else H)
    for r,(a,b) in enumerate(I[i]['profiles'][p]):
     Q[t+r].append((color[i],a,b))
   for a in Q.values():
    u=sum(h for _,h,l in a);v=sum(l for _,h,l in a)
    assert len(set(h[0] for h in a))==len(a) and u+v<=min(x['power_crane_cap'],x['max_total_cranes']) and abs(u-v)<=x['max_floor_difference']
  lb=C+F(lower,len(W));assert lb<=cost
  save('min',float(cost),dict(ships=dec,indexing='Profiles are zero-based. All unlisted eta and alpha entries are zero. Crane counts follow the selected profile.'),float(lb),cost==lb,'Exact separate yard optimization + recovery lower bounds via max(0,e_recovery-be) <= chi+rho, shared berth scheduling',dict(yard=str(C),objective=str(cost),lower=str(lb),checked_all_periods=True))
 allW=[-1]+list(W)
 base={w:serial(w) for w in allW}
 publish(base,{i:0 for i in J},0)
 def penalty(i,p,t):return I[i]['penalty']*max(0,end(i,p,t)-I[i]['be'])
 def minimum(w,i):return I[i]['penalty']*max(0,start(i,w)+min(len(p) for p in I[i]['profiles'])-1-I[i]['be'])
 def build(m,w,cap,assign=None):
  V=defaultdict(list);use=defaultdict(list);power=defaultdict(list);gap=defaultdict(list);charge=[];floor=sum(minimum(w,i) for i in J)
  for i,s in enumerate(I):
   for p,profile in enumerate(s['profiles']):
    last=min(s['bf'],s['be']) if w<0 else min(H,s['be']+(cap-floor+minimum(w,i))//s['penalty'])
    for t in range(max(start(i,w),s['ae']) if w<0 else start(i,w),last-len(profile)+2):
     if w<0 and end(i,p,t)!=s['be']:continue
     a=m.addVar(vtype=G.BINARY)
     V[i].append((a,p,t));charge.append(a*penalty(i,p,t))
     for h,(u,v) in enumerate(profile):
      use[i,t+h].append(a);power[t+h].append((u+v)*a);gap[t+h].append((u-v)*a)
   m.addConstr(q(a for a,p,t in V[i])==1)
  for t in power:
   m.addConstr(q(power[t])<=min(x['power_crane_cap'],x['max_total_cranes']))
   m.addConstr(q(gap[t])<=x['max_floor_difference']);m.addConstr(q(gap[t])>=-x['max_floor_difference'])
   occ={i:q(use[i,t]) for i in J if (i,t) in use};m.addConstr(q(occ.values())<=len(B))
   if assign is not None and len(occ)>1:
    for b in B:
     av=[m.addVar() for i in occ]
     for a,i in zip(av,occ):m.addConstr(a>=occ[i]+assign[i,b]-1)
     m.addConstr(q(av)<=1)
  return V,q(charge)
 def read(V):return {i:(p,t) for i,R in V.items() for a,p,t in R if a.X>.5}
 caps={};plans={}
 for w in allW:
  if left()<30:return
  m=model();m.Params.OutputFlag=0;m.Params.TimeLimit=max(.5,min(left()-20,90))
  cap=sum(penalty(i,*pt) for i,pt in base[w].items()) if w>=0 else 0
  V,cost=build(m,w,cap);m.setObjective(cost);m.optimize()
  if m.Status!=G.OPTIMAL:print('missing independent optimum',w,m.Status);return
  caps[w]=round(m.ObjVal);plans[w]=read(V)
  print('scenario',w,'lower',caps[w],flush=True);m.dispose()
 lb=sum(caps.values())
 publish(base,{i:0 for i in J},lb)
 edges=set()
 for w,S in plans.items():
  for i,j in itertools.combinations(J,2):
   if S[i][1]<=end(j,*S[j]) and S[j][1]<=end(i,*S[i]):edges.add((i,j))
 for mode in ['color','joint']:
  m=model();a=m.addVars(J,B,vtype=G.BINARY)
  for i in J:m.addConstr(a.sum(i,'*')==1)
  m.addConstr(a[0,0]==1)
  if mode=='color':
   for i,j in edges:
    for b in B:m.addConstr(a[i,b]+a[j,b]<=1)
  else:
   maps={}
   for w in allW:
    maps[w],c=build(m,w,caps[w],a);m.addConstr(c==caps[w])
  m.Params.TimeLimit=max(.1,left()-15);m.optimize()
  if m.SolCount:
   if mode=='joint':plans={w:read(v) for w,v in maps.items()}
   publish(plans,{i:b for (i,b),v in a.items() if v.X>.5},lb);return
  m.dispose()


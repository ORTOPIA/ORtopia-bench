"""Route-cover relaxation. Every used trip is a simple ordered request sequence
with start time >=0. Minimize absolute pickup cost independently for each
candidate sequence. Sum of charge purchased >= total consumed minus all
vehicles' usable initial energy. No fixed ordering or grouping is imposed."""
import itertools,numpy as np,gurobipy as gp,math
def cover(x,t,b,s,empty,extra,limit,model,left,inc):
 C,R,D,L,U=map(float,x['lambda_']);P=range(1,len(s));seats=x['seats'];s=np.asarray(s);b=np.asarray(b)
 q=float(x['theta_kwh_per_min']);K=x['K'];k0=K*C-K*limit*U/q
 n0=math.ceil(sum(s)/seats);mn=np.min(t[0,1:])+np.min(t[1:,0])
 # Minimum completion of h earlier trips from a full initial battery. A
 # time lower bound for service 2/3, even if depot waits are dropped.
 levels=[0.,mn,2*mn+max(0.,(2*mn*empty-limit)/q)]
 cols={};prices=[];head=0;eligible=0
 for length in range(1,seats+1):
  perm=np.array(list(itertools.permutations(range(length))))
  routes=itertools.combinations(P,length)
  while True:
   z=list(itertools.islice(routes,500 if length>=5 else 1500))
   if not z:break
   z=np.array(z);z=z[np.sum(s[z],axis=1)<=seats]
   if not len(z):continue
   a=z[:,perm].reshape(-1,length);n=len(a);head+=n
   j0=np.zeros((n,1),dtype=int);roads=t[np.hstack((j0,a)),np.hstack((a,j0))]
   dur=roads.sum(axis=1);energy=dur*empty+(roads[:,1:]*np.cumsum(s[a],axis=1)).sum(axis=1)*extra
   feasible=(energy<=limit+1e-8)&(dur<=x['T_max_min']+1e-8)
   eligible+=int(sum(feasible));offs=b[a]-np.cumsum(roads[:,:-1],axis=1)
   # Weighted absolute value is minimized on an observed offset or
   # on the nonnegative start interval's boundary.
   v=np.full((len(levels),n),1e30)
   for j in range(len(levels)):
    lo=levels[j]
    for h in range(length):
     dev=(abs(offs-np.maximum(lo,offs[:,h,None]))*s[a]).sum(axis=1)
     v[j]=np.minimum(v[j],dev)
   val=v*D+(R+L*dur+energy*U/q)[None,:];val[:,~feasible]=1e30
   scores=val.reshape(len(levels),len(z),len(perm))
   J=np.argmin(scores,axis=2);y=np.min(scores,axis=2)
   for j,row in enumerate(z):
    if y[0,j]<1e20:cols[tuple(map(int,row))]=tuple(map(float,y[:,j]))
 print('Passenger-feasible orders',head,'energy and interval eligible',eligible,'subsets',len(cols),flush=True)
 m=model();m.Params.OutputFlag=0;m.Params.Method=1
 # For slots 1/2/3, max K each. Fractional assignment of a set to the
 # round with its best departure lower bound yields a valid relaxation.
 active=list(cols)
 def solve_lp(items):
  model0=model();model0.Params.OutputFlag=0;model0.Params.Method=1
  H={p:[] for p in P};cnt=[[]for _ in levels];Y={};unit={}
  for i,r in enumerate(items):
   for w,v in enumerate(cols[r]):
    t=Y[i,w]=model0.addVar(obj=v)
    cnt[w].append(t)
    for p in r:H[p].append(t)
  A={p:model0.addConstr(gp.quicksum(H[p])==1)for p in P}
  B=[model0.addConstr(gp.quicksum(h)<=K) for h in cnt]
  model0.Params.TimeLimit=min(90,max(1,left()-18));model0.optimize();assert model0.Status==2
  return model0,Y,A,B
 m0,Y,A,B=solve_lp(active);bound=m0.ObjVal+k0;gap=inc-bound
 print('global LP',bound,'gap',gap,flush=True);assert gap>=-1e-4
 da={p:a.Pi for p,a in A.items()};db=[a.Pi for a in B]
 tight=[r for i,r in enumerate(active) if min(Y[i,w].RC for w in range(3))<gap+1e-4]
 m0.dispose();m.dispose();print('qualifying subsets',len(tight),flush=True)
 m,Y,A,B=solve_lp(tight);m.Params.TimeLimit=max(.2,min(left()-30,60))
 for a in Y.values():a.VType='B'
 m.optimize();print('integer partition',m.Status,m.ObjBound+k0,flush=True)
 safe=max(bound,min(inc,k0+m.ObjBound))
 # Split by number of service rounds to identify material candidate subsets.
 res={};tested={};assignment={}
 code=gp.quicksum(Y.values())
 for n in range(n0,K*x['pi_max']+1):
  if left()<60:break
  row=m.addConstr(code==n);m.optimize()
  assert m.Status in (2,3),m.Status
  tested[n]='eliminated' if m.Status==3 else m.ObjBound+k0
  if m.SolCount:
   res[n]=(m.ObjBound+k0,[tight[i]for (i,j),v in Y.items() if v.X>.5])
  m.remove(row)
 assert len(tested)==K*x['pi_max']+1-n0
 assert all(v=='eliminated' or v>=inc+1e-5 or n==K*x['pi_max'] for n,v in tested.items())
 for (i,w),v in Y.items():
  v.LB=1;m.optimize()
  assert m.Status in (2,3),m.Status
  if m.Status==2 and m.ObjBound+k0<=inc+1e-4:assignment[tight[i],w]=inc+1e-4-k0-m.ObjBound+cols[tight[i]][w]
  v.LB=0
 m.dispose()
 print('eligible roles',len(assignment),'counts',tested,flush=True)
 print('partition optima',res,flush=True)
 return safe-.0001,dict(subsets=len(cols),orders=head,eligible=eligible,assignment_LP=bound,eligible_subsets=len(tight),maximum_cost=inc,count_tests=tested,eligible_roles=len(assignment)),assignment,levels


from solve_network import *
def solve():
 m=model();E=x['arcs'];K=x['orders'];S=[x['nominal']]+x['scenarios']
 I=range(len(E));J=range(len(K));W=sum(s['days'] for s in S);c=x['carbon']
 assert [e['arc'] for e in E]==[[0,2],[0,1],[1,2],[0,2],[1,2]]
 assert [e['mode'] for e in E]==['road','road','air','rail','road']
 beta=m.addVars(I,vtype=G.BINARY)
 Y=m.addVars(I,vtype=G.INTEGER)
 for i,e in enumerate(E):
  beta[i].Start=Y[i].Start=0
  Y[i].UB=sum(math.ceil(k['quantity']/e['v']) for k in K)
 spend=x['prep']*beta.sum()
 obj=spend+q(Y[i]*(e['f']+e['km']*e['road']) for i,e in enumerate(E))
 stages=[]
 for s0,s in enumerate(S):
  g=m.addVars(I,vtype=G.BINARY,ub=int(s0>0));b=m.addVars(I,ub=1)
  X=m.addVars(J,I);Z=m.addVars(J,I,vtype=G.BINARY);V=m.addVars(J,I,vtype=G.INTEGER)
  H=m.addVars(I,vtype=G.INTEGER);L=m.addVars(I,vtype=G.INTEGER)
  U=m.addVars(J);A=m.addVars(J);DL=m.addVars(J);N=m.addVars(J,vtype=G.INTEGER)
  stages.append((g,X,Z,V,H,L,U,A,DL,N))
  m.addConstr(spend+x['recover']*g.sum()+(x['discount']-x['recover'])*b.sum()<=x['budget'])
  o=x['recover']*g.sum()+x['lost']*U.sum()+x['late_per_min']*DL.sum()+(x['transfer_cost']+c*x['transfer_emission'])*N.sum()
  for i,e in enumerate(E):
   m.addConstr(b[i]<=g[i]);m.addConstr(b[i]<=beta[i]);m.addConstr(b[i]>=g[i]+beta[i]-1)
   m.addConstr(X.sum('*',i)<=e['q']*(1-s['g'][i]*.001+.2*beta[i]+.5*g[i]))
   m.addConstr(X.sum('*',i)<=e['v']*H[i])
   m.addConstr(H[i]<=Y[i])
   m.addConstr(V.sum('*',i)==H[i]+L[i])
   o+=(e['c']+e['km']*(c*e['e']+e['social']))*X.sum('*',i)+(e['cc']+c*e['ec'])*L[i]
  for j,k in enumerate(K):
   r=k['quantity'];U[j].UB=r
   m.addConstr(X[j,0]+X[j,1]+X[j,3]==(r-U[j] if k['origin']==0 else 0))
   m.addConstr(X[j,2]+X[j,4]-X[j,1]==(r-U[j] if k['origin']==1 else 0))
   # Only the road-to-air transfer at hub 1 can be strictly positive.
   if k['origin']==0:m.addConstr(N[j]>=X[j,2])
   else:N[j].UB=0
   t=x['implementation_minutes']*g.sum()+x['transfer_minutes']*N[j]
   for i,e in enumerate(E):
    z=Z[j,i];v=V[j,i];a=X[j,i];h=s['increase'][i]*.001
    m.addConstr(a>=z);m.addConstr(a<=r*z);m.addConstr(a<=v*e['v'])
    m.addConstr(v<=math.ceil(r/e['v'])*z)
    if r<=e['v']:m.addConstr(v==z)
    t+=e['t']*(1+h)*z
    if h:
     u=m.addVar(ub=1);m.addConstr(u<=z);m.addConstr(u<=g[i]);m.addConstr(u>=z+g[i]-1)
     t-=.7*h*e['t']*u
   m.addConstr(A[j]>=t);m.addConstr(DL[j]>=A[j]-k['due_minutes'])
  obj+=o*(s['days']/W)
 m.setObjective(obj)
 def extract(get):
  vec=lambda y:[round(get(v)) for v in y.values()]
  mat=lambda y,cast:[[cast(get(y[j,i])) for i in I] for j in J]
  return dict(beta=vec(beta),Y=vec(Y),scenarios=[dict(gamma=vec(g),X=mat(X,float),Z=mat(Z,round),Y_order=mat(V,round),total_use=vec(H),consolidation=vec(L),transfers=[[0,n,0] for n in vec(N)],U=list(map(get,U.values())),A=list(map(get,A.values())),DL=list(map(get,DL.values()))) for g,X,Z,V,H,L,U,A,DL,N in stages])
 run(m,extract,'Shared fleet, exact recovery/transport MILP in BRL',scale=.001,safety=0)


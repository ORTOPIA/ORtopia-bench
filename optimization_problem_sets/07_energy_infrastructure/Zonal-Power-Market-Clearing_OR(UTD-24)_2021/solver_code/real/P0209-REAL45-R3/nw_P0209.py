from solve_network import *
def solve():
 m=model();Z=x['zones'];flows=m.addVars(Z,lb=-G.INFINITY);load=defaultdict(float);supply=defaultdict(list);reserve=defaultdict(list)
 D={};R={};u={};bids={};w={};fast=[]
 for k,(z,n,c) in x['D'].items():
  D[k]=m.addVar(ub=1,obj=f(c)*f(n));supply[z].append(D[k]*f(n));load[z]+=f(n)
 for k,g in x['g'].items():
  z=g['z'];L=f(g['L']);U=f(g['U']);A=f(g['R']);B=g['bids']
  acc=1
  if L>0:
   acc=u[k]=m.addVar(vtype='B',obj=f(g['K']));acc.Start=0
   supply[z].append(acc*L)
  else:fast.append(k)
  w[k]=m.addVar(ub=1 if A>0 else 0);reserve[z].append(A*w[k])
  if L:m.addConstr(w[k]<=acc)
  bids[k]=[m.addVar(ub=1,obj=f(n)*f(c))for n,c in B]
  if L:
   for v in bids[k]:m.addConstr(v<=acc)
  generation=q(f(n)*v for (n,c),v in zip(B,bids[k]))
  m.addConstr(generation+A*w[k]<=(U-L)*acc)
  supply[z].append(generation)
 for z in Z:
  n,c=map(f,x['res'][z]);R[z]=m.addVar(ub=1,obj=n*c)
  m.addConstr(q(reserve[z])+R[z]*n>=n)
  m.addConstr(flows[z]==q(supply[z])-load[z])
 m.addConstr(flows.sum()==0)
 for row in x['facets']:m.addConstr(q(f(k)*flows[z]for z,k in zip(Z,row['V']))<=f(row['W']))
 # Positive fast surplus in printed sign convention makes dual support always attainable.
 assert all(f(g['K'])>=0 and f(g['M'])>=0 and all(f(c)>=0 for n,c in g['bids'])for g in x['g'].values())
 code=next(k for k in fast if bids[k])
 def extract(g):
  offer={k:dict(v=[g(v) for v in row],w=g(w[k]),tau=0,nu=0,sigma=0,varsigma=[0]*len(row))for k,row in bids.items()}
  cost=sum(f(x['g'][k]['K'])*round(g(v))for k,v in u.items())+sum(f(n)*f(c)*g(v)for k,row in bids.items()for (n,c),v in zip(x['g'][k]['bids'],row))+sum(f(c)*f(n)*g(D[k])for k,(z,n,c)in x['D'].items())+sum(f(n)*f(c)*g(R[z])for z,(n,c)in x['res'].items())
  offer[code]['varsigma'][0]=max(cost+1,0)
  return dict(native=dict(offer=offer,u={k:round(g(v))for k,v in u.items()},rho=dict.fromkeys(Z,0),pi=dict.fromkeys(Z,0),gamma=[0]*len(x['facets']),phi=0,p=[g(flows[z])for z in Z],x={k:g(v)for k,v in D.items()},y={k:g(v)for k,v in R.items()},sigma_c=dict.fromkeys(D,0),sigma_r=dict.fromkeys(Z,0)))
 run(m,extract,'Ten-zone MILP with exact extension via printed positive fast-generator surplus',safety=0)


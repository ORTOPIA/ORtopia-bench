from solve_network import *
def solve():
 m=model();P=x['ports'];K=x['programs'];T=x['T'];c=x['lambda_cents']
 y={};flows={};ports=defaultdict(list);terms=defaultdict(list);C=range(len(P));F0=x['first_production'];G0=x['last_delivery']
 assert all((F0[t]<=s)==(G0[s]>=t)for s in range(T)for t in range(s,T))
 m.Params.MIPFocus=2
 for i,options in enumerate(K):
  for j,plan in enumerate(options):
   y[i,j]=m.addVar(vtype='B',obj=-plan['value_cents']*T*f(x['beta2']));y[i,j].Start=int(j==0)
   for a,(s,l,n,*attr) in enumerate(plan['lots']):
    prod=[]
    for p in C:
     for r,qs in enumerate(P[p]['products'][l]):
      for t in range(s,G0[s]+1):
       v=m.addVar();flows[i,j,a,p,r,t]=v
       prod.append(v);ports[p,t].append(v)
       for k,(lo,hi)in enumerate(qs):
        terms[p,t,l,r,k,'high'].append((attr[k]-hi)*v)
        terms[p,t,l,r,k,'low'].append((lo-attr[k])*v)
    m.addConstr(q(prod)==n*y[i,j])
  m.addConstr(q(y[i,j]for j in range(len(options)))==1)
 for (p,t),row in ports.items():m.addConstr(q(row)<=P[p]['capacity'])
 for (_,t,l,r,k,_),row in terms.items():m.addConstr(m.addVar(obj=c[k]*f(x['beta1']))>=q(row))
 def extract(g):
  idx=[max(range(len(o)),key=lambda j:g(y[i,j]))for i,o in enumerate(K)]
  sol=[[i,a,p,r,t,g(v)]for (i,j,a,p,r,t),v in flows.items()if j==idx[i] and g(v)>1e-10]
  return dict(plan_indices=idx,flows=sol,unit='USD')
 run(m,extract,'Integrated mine-plan MILP with 24-month recourse and epigraph convex quality penalties, USD',scale=.01)


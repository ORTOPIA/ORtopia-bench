from api import *
import numpy as np, gurobipy as gp,functools,statistics
from gurobipy import GRB as G,quicksum as qs
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from fractions import Fraction as F

# Exact shortest-path recursion in a layered assignment graph for every eligible subset.
from decimal import Decimal
gates=x['gate_layers'];N=len(x['hardware_sites'])
mats=[v for _,_,v in x['edge_costs']]+[v for _,_,_,v,_ in x['crosstalk_costs']]+x['site_costs']
scale=10**max(-Decimal(str(t)).as_tuple().exponent for t in mats)
def exact(t):
 q=F(t)*scale;assert q.denominator==1
 return int(q)
site=list(map(exact,x['site_costs']))
arcs={(a,b):exact(w)for a,b,w in x['edge_costs']}
cross={(a,b,c):exact(w)for a,b,c,w,_ in x['crosstalk_costs']}
assert F(x['lambda'])==F(1,2)
import networkx as nx
G0=nx.DiGraph(list(arcs));dist=dict(nx.all_pairs_shortest_path_length(G0))
assert all((b,a)in arcs for a,b in arcs) and len(gates[0])==2 and len(set(itertools.chain(*gates[0])))==4
subsets=sorted({tuple(sorted((a,b,c,d,e)))for a,b in arcs for c,d in arcs if a<b and c<d and len({a,b,c,d})==4 for e in range(N) if e not in (a,b,c,d)})
assert len(subsets)==6985
perm=np.array(list(permutations(range(5))),dtype=np.int32)
adj=np.zeros((N,N),bool)
for i,j in arcs:adj[i,j]=True
best=None
for cnt,S in enumerate(subsets,1):
 states=np.array(S)[perm]
 sc=sum(site[i] for i in S)
 fee={(a,b):v+sum(cross.get((a,b,z),0)for z in S)for (a,b),v in arcs.items()if a in S and b in S}
 prev={}
 for l,L in enumerate(gates):
  ok=np.ones(120,bool)
  for u,v in L:ok&=adj[states[:,u],states[:,v]]
  nxt={}
  for q in map(tuple,states[ok].tolist()):
   w=sc+sum(fee[q[u],q[v]] for u,v in L)
   if l==0:nxt[q]=(w,[q])
   else:
    if not prev:break
    cost,seq=min((co+scale*sum(dist[i][j]for i,j in zip(old,q)),arr)for old,(co,arr)in prev.items())
    if best is None or cost+w<best:nxt[q]=(cost+w,seq+[q])
  prev=nxt
  if not prev:break
 if prev:
  best,route=min(prev.values())
  print(cnt,best/(2*scale))
  def publish(final):
   trans=[[[i,j,dist[i][j]]for i,j in zip(q,r)]for q,r in zip(route,route[1:])]
   links=[[[q[a],q[b]]for a,b in L]for q,L in zip(route,gates)]
   assert sum(sum(z[2]for z in row)for row in trans)*scale+sum(sum(site[i]for i in q)+sum(arcs[q[a],q[b]]+sum(cross.get((q[a],q[b],i),0)for i in q)for a,b in L)for q,L in zip(route,gates))==best
   save('min',best/(2*scale),dict(layout=route,transitions=trans,gates=links),best/(2*scale)if final else 0,final,'Integer scaled layered shortest paths over all eligible subsets',dict(checked_subsets=cnt,numerator=best,denominator=2*scale))
  publish(False)
publish(True)

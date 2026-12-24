from solve_network import *
def solve():
 m=model();n=x['nodes'];J=range(4);I=range(20);L=range(3);z={};A=[];iq={};dec={}
 def var(key,c,kind='C'):
  dec[key]=m.addVar(vtype=kind,obj=c);return dec[key]
 for j,t in enumerate(n):
  p=t['parent'];a=A[p]+[p] if j else []
  A.append(a);mass=t['mass']/10000.
  if len(a)<4:
   for k in L:
    z[j,k]=var(('start',j,k),mass*x['cost'][k]*(5-len(a)),'B');z[j,k].Start=0
  else:m.addConstr(q(z[r,k]for r in a for k in L)<=1)
  y={(i,b):var(('y',j,i,b),t['f'][i][b]*mass)for i in I for b in J}
  for i in I:
   w=var(('w',j,i),mass*x['penalty'][i]);m.addConstr(w+q(y[i,b]for b in J)>=t['d'][i])
  for b in J:
   prev=iq[p,b]if j else x['I'][b]
   inv=iq[j,b]=var(('inventory',j,b),mass*x['holding'][b])
   prod=var(('v',j,b),mass*t['q'][b])
   m.addConstr(inv+q(y[i,b]for i in I)==prod+prev)
   m.addConstr(prod<=x['C'][b]+q((len(a)-l)*x['K'][k][b]*z[r,k]for l,r in enumerate(a)for k in L))
 def extract(g):
  return {'model':{'decisions':[[list(k),round(g(v)) if k[0]=='start' else g(v)]for k,v in dec.items()if abs(g(v))>1e-10]},'unit':'USD'}
 run(m,extract,'Stochastic deterministic equivalent on the full scenario tree, USD',scale=.01,safety=0)


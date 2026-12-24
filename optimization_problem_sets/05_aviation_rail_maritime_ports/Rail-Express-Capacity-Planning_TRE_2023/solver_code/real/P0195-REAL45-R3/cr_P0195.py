from api import *
import numpy as np, gurobipy as gp,functools,statistics
from gurobipy import GRB as G,quicksum as qs
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from fractions import Fraction as F

"""Conditional Jensen upper bounds and exact full-distribution integer recourse."""
P=x['passenger'];A=x['K1'];B=x['K3'];K=[A]+P+[B]
J=range(len(P));I=range(len(x['I']));S=range(len(x['S']));T=range(len(K));W=range(len(x['loads']))
blocks=x['blocks'];BID=[blocks.index(k['block']) for k in P]
levels=x['levels'];weights=x['weights'];D=x['loads'];dwt=x['demand_weights']
n=len(P);N=x['N'];Q=x['c2']
assert x['predecessor']==[[0,1,0],[0,0,1],[0,0,0]] and len(S)==3
g1=np.array(x['g1'],int);g2=np.array(x['g2'],int);qd=np.array([k['Q'] for k in K],int)
assert np.all((g1-g2).cumsum(axis=1)>=0)
rev=300*np.array(x['cP3'],int)-np.array([k['cP1_300'] for k in K],int)
reject=np.array(x['cP2'],int)*300
fixed=[3*k['seat_loss_cost_cent'] for k in P]+[3*B['F2_cent']]
states=list(product(range(len(levels)),repeat=len(blocks)))
weight={w:math.prod(a[i] for i,a in zip(w,weights)) for w in states}
totalwt=sum(weight.values())*sum(dwt)
assert totalwt==math.prod(sum(a) for a in weights)*sum(dwt)
def build(name):
 m=model(name);m.Params.OutputFlag=0;m.Params.OptimalityTol=1e-9;m.Params.FeasibilityTol=1e-9;m.Params.IntFeasTol=1e-9;m.Params.MIPGapAbs=1e-7
 return m
def fees(a,b):return sum(t*c for t,c in zip(a+[b],fixed))
def recourse(m,w,cap,freight,opts='C'):
 y=m.addVars(T,I,vtype=opts);th=m.addVars(I,vtype=opts)
 for i in I:m.addConstr(y.sum('*',i)+th[i]==D[w][i])
 m.addConstr(y.sum(0,'*')<=A['c1'])
 rc=[m.addConstr(y.sum(j+1,'*')<=cap[j])for j in J]
 for k in T:
  onboard=gp.LinExpr()
  for s in S:
   board=qs(y[k,i]for i in I if g1[i,s]);off=qs(y[k,i]for i in I if g2[i,s])
   m.addConstr(board+off<=int(qd[k,s]));onboard+=board-off
   if k==n+1:m.addConstr(onboard<=B['c3']*freight)
  # Each parcel touches exactly two handling positions. Rounded total
  # is implied by the integral handling bounds and remains a valid cut.
  m.addConstr(y.sum(k,'*')<=int(sum(qd[k])//2))
 o=qs(y[k,i]*int(rev[k,i]) for k in T for i in I)-qs(th[i]*int(reject[i])for i in I)
 return y,th,rc,o
def master(parts,excluded):
 m=build('Stage1');a=m.addVars(n,vtype='I',ub=N);u=m.addVars(n,vtype='B');b=m.addVar(vtype='B')
 for j in J:m.addConstr(a[j]>=u[j]);m.addConstr(a[j]<=N*u[j])
 if excluded:
  select=m.addVars(n,N+1,vtype='B')
  for j in J:
   m.addConstr(select.sum(j,'*')==1)
   m.addConstr(a[j]==qs(v*select[j,v] for v in range(N+1)))
  for past in excluded:
   m.addConstr(qs(select[j,past[j]] for j in J)+(b if past[n] else 1-b)<=n)
 o=-sum(fixed[j]*a[j] for j in J)-fixed[-1]*b
 for w,group in parts:
  gmass=sum(weight[s]for s in group)
  av=[sum(weight[s]*levels[s[t]] for s in group)/gmass for t in range(len(blocks))]
  cap=[Q*a[j]+av[BID[j]]*(1-u[j])for j in J]
  y,th,rc,cost=recourse(m,w,cap,b)
  o+=cost*(gmass*dwt[w]/totalwt)
 m.setObjective(o/300,G.MAXIMIZE);m.Params.TimeLimit=max(.2,min(left()-35,240))
 m.optimize()
 assert m.SolCount,m.Status
 alpha=[round(a[j].X)for j in J];beta=round(b.X)
 print('Jensen',len(parts),alpha,beta,m.ObjVal,m.ObjBound,'status',m.Status,flush=True)
 bound=m.ObjBound;opt=m.Status==G.OPTIMAL;m.dispose()
 return alpha,beta,bound,opt
def evaluate(alpha,beta):
 # Hold the here-and-now choice fixed. Only unreserved blocks need a
 # load-level key. Re-optimize every remaining scenario and retain all
 # integer decisions. A fractional LP solution triggers an exact MILP.
 groups={};decision=[];maps=[];profit=0;upper=0;groupval={};frac=0;miss=0
 active=sorted({BID[j]for j in J if not alpha[j]})
 for w in W:
  lookup={};m=build('recourse');y,th,rc,o=recourse(m,w,[0]*n,beta)
  m.setObjective(o,G.MAXIMIZE);m.Params.Method=1
  # Keep a basis for inexpensive repeated dual-simplex optimization.
  m.Params.Presolve=0;m.update();V=[y[k,i] for k in T for i in I];row=[]
  for s in states:
   key=tuple(s[t] for t in active)
   if key not in lookup:
    cap=[alpha[j]*Q if alpha[j] else levels[s[BID[j]]] for j in J]
    for j in J:rc[j].RHS=cap[j]
    m.optimize();assert m.Status==G.OPTIMAL
    M=m;v=V;ub=m.ObjVal
    sol=np.array(m.getAttr('X',V))
    if np.max(np.abs(sol-np.rint(sol)))>1e-6:
     frac+=1;M=build('integer recourse');vt,_,_,cost=recourse(M,w,cap,beta,'I')
     M.setObjective(cost,G.MAXIMIZE);M.optimize();assert M.Status==G.OPTIMAL
     sol=np.array(M.getAttr('X',[vt[k,i] for k in T for i in I]))
    mat=np.rint(sol).astype(np.int64).reshape(len(T),len(I))
    rejectrow=np.array(D[w])-mat.sum(axis=0);load=(mat@(g1-g2)).cumsum(axis=1)
    assert np.all(mat>=0) and np.all(rejectrow>=0)
    assert mat[0].sum()<=A['c1'] and np.all(mat[1:-1].sum(axis=1)<=cap)
    assert np.all(mat@(g1+g2)<=qd) and np.all(load>=0) and np.all(load[-1]<=beta*B['c3'])
    score=int(np.sum(mat*rev)-rejectrow@reject)
    assert abs(score-M.ObjVal)<.01 and score<=ub+.01
    if M!=m:M.dispose()
    sparse=[[int(k),int(i),int(mat[k,i])]for k,i in zip(*np.nonzero(mat))]
    idx=len(decision);decision.append(dict(gamma=sparse,theta=rejectrow.tolist(),onboard=load.tolist()))
    lookup[key]=(idx,score,ub,int(sum(rejectrow)))
   idx,score,ub,missing=lookup[key];row.append(idx);wt=weight[s]*dwt[w]
   profit+=wt*score;upper+=wt*ub;miss+=wt*missing
   groupval[w,s]=score
  maps.append(row);m.dispose()
  print('load',w,'distinct',len(lookup),'MILP recourse',frac,'time left',left(),flush=True)
 raw=profit-fees(alpha,beta)*totalwt;val=F(raw,300*totalwt)
 dec=dict(alpha=alpha,mu=[int(a>0) for a in alpha],beta=beta,recourse=dict(decisions=decision,index=maps,indexing='Zero-based index[demand][lexicographic block level tuple] selects decisions. Train rows K1, passenger in input order, K3. gamma sparse [train,order,count], omitted values zero. theta by order. onboard=lambda by train and station.'))
 checks=dict(checked_scenarios=len(W)*len(states),distinct_load_states=len(decision),fractional_recourse_lp=frac,expected_rejected=str(F(miss,totalwt)),exact_expected_CNY=str(val),conditional_lp_upper=(upper/totalwt-fees(alpha,beta))/300)
 return val,dec,checks,groupval
def main():
 # A conditional LP solution at mean unreserved capacities bounds
 # every admissible reservation vector from above. Enumerate only the
 # vectors not pruned by that bound, by excluding tested integer vectors.
 parts=[(w,states)for w in W];done={};best=-1e99;bestub=1e99
 while left()>60:
  alpha,beta,ub,optimal=master(parts,done)
  stage=tuple(alpha)+(beta,)
  assert stage not in done
  if done and ub<=float(best)+1e-8:
   evidence=bcheck.copy();evidence.update(remaining_jensen_upper=ub,integer_stages_evaluated=len(done),stage_results={str(k):str(v) for k,v in done.items()})
   save('max',float(best),bdec,max(float(best),ub),True,'Conditional Jensen MILP eliminates remaining stages; exact integer all-scenario recourse for retained stages, CNY',evidence)
   return
  bestub=min(bestub,max(float(best),ub))
  val,dec,checks,groupval=evaluate(alpha,beta)
  assert val<=ub+1e-6
  done[stage]=val
  if val>best:best=val;bdec=dec;bcheck=checks
  evidence=bcheck.copy();evidence.update(integer_stages_evaluated=len(done))
  save('max',float(best),bdec,max(float(best),bestub),False,'Conditional Jensen MILP and full integer recourse by first-stage elimination, CNY',evidence)
main()

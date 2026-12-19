"""Complete stop-indexed CTDRSP-FL MILP, original paper Eq(1)-(37).
Initial-stop ordering Eq29 is x_ius+x_jus-1 (not predecessor s-1).
"""
import gurobipy as gp,itertools,math
from gurobipy import GRB
from constraint_validation import checked_optimize

def solve(raw,time_limit=3600):
 if raw.get('receiver_sites',{}).get('encoding')=='commercial_address_customers_v1':
  from receiver_network import solve_receivers
  return solve_receivers(raw,time_limit)
 d=raw['model_data'];V=d['V'];C=d['C'];CU=d['C_U'];CT=d['C_T'];U=d['U'];S=d['S'];last=S[-1];end=d['end'];M=d['M'];get=lambda name,*ix:d[name][','.join(map(str,ix))]
 m=gp.Model('P191_full_source');m.Params.Threads=2;m.Params.TimeLimit=time_limit;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-8;m.Params.NumericFocus=2
 y=m.addVars(V,S,vtype=GRB.BINARY,name='y');x=m.addVars(C,U,S,vtype=GRB.BINARY,name='x');w=m.addVars(C,C,S,vtype=GRB.BINARY,name='w');aT=m.addVars(S,lb=0,name='aT');dT=m.addVars(S,lb=0,name='dT');aU=m.addVars(C,lb=0,name='aU');dU=m.addVars(C,lb=0,name='dU');b=m.addVars(C,lb=0,name='b');e=m.addVars(C,lb=0,name='e');t=m.addVar(lb=0,name='completion');ss=gp.quicksum
 X=lambda i,s:ss(x[i,u,s] for u in U) if s in S else 0
 H=lambda s:ss(get('H',j)*y[j,s] for j in V)
 G=lambda s:ss(get('G',j)*y[j,s] for j in V)
 Y=lambda i:ss(y[i,s] for s in S)
 m.setObjective(t,GRB.MINIMIZE);m.addConstr(t>=aT[last],name='2');m.addConstr(aT[0]==0,name='time_origin')
 for i in C:
  m.addConstr(t>=aU[i]+get('G',end)*X(i,last-1),name='3')
  for u in U:m.addConstr(x[i,u,last]==0,name='no_launch_after_final')
  if i in CT:
   m.addConstr(Y(i)==1,name='truck_only')
   for u,s in itertools.product(U,S):m.addConstr(x[i,u,s]==0,name='truck_only_drone_domain')
  else:m.addConstr(ss(x[i,u,s] for u in U for s in S[:-1])+Y(i)==1,name='service')
  m.addConstr(e[i]>=b[i]+get('VT',i)-M*(1-Y(i)),name='25');m.addConstr(b[i]<=M*Y(i),name='26');m.addConstr(e[i]<=M*Y(i),name='27')
 m.addConstr(y[0,0]==1);m.addConstr(y[end,last]==1)
 for i in V:
  if i!=end:m.addConstr(Y(i)<=1,name='node_once')
 for s in S:
  m.addConstr(ss(y[i,s] for i in V)==1,name='stop_one');m.addConstr(dT[s]>=aT[s],name='15')
  if s<last:
   m.addConstr(y[end,s]<=y[end,s+1],name='absorbing_end')
   for i,j in itertools.product(V,V):m.addConstr(aT[s+1]>=dT[s]+get('RT',i,j)-M*(2-y[i,s]-y[j,s+1]),name='14')
  for u in U:m.addConstr(ss(x[i,u,s] for i in C)<=1,name='one_launch')
  for i in C:
   m.addConstr(dT[s]>=dU[i]-M*(1-X(i,s)),name='17');m.addConstr(dU[i]>=aT[s]+H(s)-M*(1-X(i,s)),name='19');m.addConstr(b[i]>=aT[s]-M*(1-y[i,s]),name='24')
   if s>0:
    m.addConstr(dT[s]>=aU[i]+G(s)-M*(1-X(i,s-1)),name='16');m.addConstr(dT[s]>=e[i]-M*(1-y[i,s]),name='18')
   if s<last:
    m.addConstr(aU[i]>=aT[s+1]-M*(1-X(i,s)),name='22')
    for j in C:
     for u in U:m.addConstr(dU[j]>=aU[i]+G(s)+H(s)-M*(2-x[i,u,s]-x[j,u,s+1]),name='20')
    for start,stop in itertools.product(V,V):
     m.addConstr(aU[i]>=dU[i]+ss(get('RU',start,i,stop,u)*x[i,u,s] for u in U)+get('VU',i)-M*(3-X(i,s)-y[start,s]-y[stop,s+1]),name='21')
     m.addConstr(aU[i]-dU[i]<=ss(get('E',start,i,stop,u)*x[i,u,s] for u in U)+M*(3-X(i,s)-y[start,s]-y[stop,s+1]),name='23')
  for i,j in itertools.product(C,C):
   if i>j:m.addConstr(w[i,j,s]+w[j,i,s]>=X(i,s)+X(j,s)+(X(i,s-1)+X(j,s-1)+y[i,s]+y[j,s]-1 if s>0 else -1),name='28_29')
   m.addConstr(dU[i]>=dU[j]+H(s)-M*(3-w[j,i,s]-X(i,s)-X(j,s)),name='31')
   m.addConstr(b[i]>=dU[j]-M*(3-w[j,i,s]-y[i,s]-X(j,s)),name='36')
   m.addConstr(dU[i]>=e[j]+H(s)-M*(3-w[j,i,s]-X(i,s)-y[j,s]),name='37')
   if s>0:
    m.addConstr(aU[i]>=aU[j]+G(s)-M*(3-w[j,i,s]-X(i,s-1)-X(j,s-1)),name='30')
    m.addConstr(aU[j]>=dU[i]-M*(2+w[j,i,s]-X(j,s-1)-X(i,s)),name='32')
    m.addConstr(dU[i]>=aU[j]+G(s)+H(s)-M*(3-w[j,i,s]-X(j,s-1)-X(i,s)),name='33')
    m.addConstr(aU[i]>=e[j]-M*(3-w[j,i,s]-X(i,s-1)-y[j,s]),name='34')
    m.addConstr(b[i]>=aU[j]+G(s)-M*(3-w[j,i,s]-X(j,s-1)-y[i,s]),name='35')
 # Complete all-truck seed, all real customers retained.
 route=[0];todo=set(C)
 while todo:
  j=min(todo,key=lambda j:get('RT',route[-1],j));route.append(j);todo.remove(j)
 route+=[end]*(len(S)-len(route))
 if len(route)==len(S):
  for i,s in itertools.product(V,S):y[i,s].Start=int(route[s]==i)
 for var in list(x.values())+list(w.values()):var.Start=0
 checked_optimize(m)
 result={'status':{2:'optimal',3:'infeasible',9:'time_limit'}.get(m.Status,str(m.Status)),'objective_value':m.ObjVal if m.SolCount else None,'bound':m.ObjBound if m.SolCount and math.isfinite(m.ObjBound) else None,'gap':m.MIPGap if m.SolCount and math.isfinite(m.MIPGap) else None}
 if m.SolCount:result['variables']={v.VarName:v.X for v in m.getVars()};result['validation']=m._full_constraint_validation
 return result

import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

import json,math

def solve_branch(data,branch='conditional_energy_repair',time_limit=3600):
 if branch!='conditional_energy_repair':raise ValueError('Only conditional_energy_repair is the current TeX model')
 d=data['model_data'];I=d['I'];W=d['W'];K=d['K'];n=len(I);end=n+1;pairs=[(i,j) for i in I for j in I if i<j];arcs=[(0,j) for j in I]+pairs+[(i,end) for i in I];repaired=branch=='conditional_energy_repair'
 m=gp.Model('P148_'+branch);m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.MIPGap=0;m.Params.DualReductions=0
 x=m.addVars([(w,k,i,j) for w in W for k in K for i,j in arcs],vtype=GRB.BINARY,name='x')
 before=m.addVars(W,K,I,lb=0,name='ebar');after=m.addVars(W,K,I,lb=0,name='e')
 charge=m.addVars([(w,k,i,j) for w in W for k in K for i,j in pairs],lb=0,name='e_charge');de=m.addVars(list(charge),lb=0,name='delta_e');tm=m.addVars(list(charge),lb=0,name='t_charge')
 cost=gp.LinExpr();B=d['bins'];M=d['M2'];M1=d['M1']
 def bin_account(name,total,upper,lower,E,active=None):
  soc=m.addVars(range(len(B)),lb=0,name=name);flags=m.addVars(range(len(B)),vtype=GRB.BINARY,name=name+'_flag');m.addConstr(gp.quicksum(soc.values())==total,name=name+'_sum')
  for h,b in enumerate(B):
   m.addConstr(soc[h]<=(b['upper']-b['lower'])*flags[h]);m.addConstr(soc[h]<=upper-b['lower']+1-flags[h]);m.addConstr(soc[h]<=b['upper']-lower+1-flags[h])
   if active is not None:m.addConstr(flags[h]<=active)
  return E*gp.quicksum(b['cost']*soc[h] for h,b in enumerate(B))
 for w in W:
  for k in K:
   kd=d['types'][k];E=kd['E'];lo=kd['SOC_min']*E;hi=kd['SOC_max']*E
   m.addConstr(gp.quicksum(x[w,k,0,j] for j in I)<=d['fleet'][w][k]);m.addConstr(gp.quicksum(x[w,k,i,end] for i in I)<=d['fleet'][w][k])
   for i in I:
    visit=gp.quicksum(x[w,k,i,j] for j in I+[end] if j>i);m.addConstr(visit==gp.quicksum(x[w,k,j,i] for j in [0]+I if j<i));cost+=kd['fixed_cost']*x[w,k,0,i]
    before[w,k,i].LB=lo;before[w,k,i].UB=hi;after[w,k,i].LB=lo;after[w,k,i].UB=hi
    init=d['start_energy'][w][k][str(i)];m.addConstr(hi-before[w,k,i]>=M*(x[w,k,0,i]-1)+init);m.addConstr(hi-before[w,k,i]<=M*(1-x[w,k,0,i])+init)
    m.addConstr(before[w,k,i]-after[w,k,i]==d['trip_energy'][k][str(i)]*visit)
    cost+=bin_account(f'trip_{w}_{k}_{i}',(before[w,k,i]-after[w,k,i])/E,before[w,k,i]/E,after[w,k,i]/E,E)
    # Initial deadheading variables completed using same interval rule, but omitted from objective in immutable02.
    bin_account(f'initial_{w}_{k}_{i}',init*(x[w,k,0,i] if repaired else 1)/E,kd['SOC_max'],before[w,k,i]/E,E,x[w,k,0,i] if repaired else None)
   for i,j in pairs:
    key=(w,k,i,j);a=x[key];dh=d['deadhead_energy'][k][f'{i},{j}'];travel=d['deadhead_time'][f'{i},{j}'];chg=charge[key];t=tm[key]
    m.addConstr(d['departure'][str(j)]-d['arrival'][str(i)]-d['theta']-travel-t>=M1*(a-1))
    m.addConstr(before[w,k,j]-after[w,k,i]>=M*(a-1)+d['sigma']*t-a*dh);m.addConstr(before[w,k,j]-after[w,k,i]<=M*(1-a)+d['sigma']*t-a*dh)
    if repaired:
     m.addConstr(chg==d['sigma']*t);m.addConstr(chg-before[w,k,j]+after[w,k,i]-a*dh<=M*(1-a));m.addConstr(chg-before[w,k,j]+after[w,k,i]-a*dh>=-M*(1-a))
    else:m.addConstr(chg==before[w,k,j]-after[w,k,i]+a*dh)
    m.addConstr(chg<=a*M);m.addConstr(de[key]<=chg);m.addConstr(de[key]>=chg-(1-a)*M);cost+=d['beta']*de[key]
    if k==d['single_type'] and i in d['off_peak'] and j in d['peak']:m.addConstr(a==0)
    cost+=bin_account(f'charge_{w}_{k}_{i}_{j}',chg/E,(before[w,k,j]+dh)/E,after[w,k,i]/E,E,a if repaired else None)
    cost+=bin_account(f'deadhead_{w}_{k}_{i}_{j}',dh*(a if repaired else 1)/E,(before[w,k,j]+dh)/E,before[w,k,j]/E,E,a if repaired else None)
 for j in I:m.addConstr(gp.quicksum(x[w,k,i,j] for w in W for k in K for i in [0]+I if i<j)==1)
 m.setObjective(cost,GRB.MINIMIZE);m.optimize();ret={'branch':branch,'status':{2:'optimal',3:'infeasible',9:'time_limit'}.get(m.Status,str(m.Status)),'objective':m.ObjVal if m.SolCount else None,'bound':None,'gap':None}
 if m.SolCount:
  ret['validation']=_validation.audit_gurobi_model(m);ret['decision_values']={v.VarName:v.X for v in m.getVars()}
  if not ret['validation']['passed']:ret['status']='validation_failed'
  ret['bound']=m.ObjBound;ret['gap']=m.MIPGap;ret['arcs']=[list(key) for key,v in x.items() if v.X>.5];ret['charging']={str(key):v.X for key,v in charge.items() if v.X>1e-7};ret['max_constraint_residual']=max([0]+[abs(m.getRow(c).getValue()-c.RHS) if c.Sense=='=' else max(0,m.getRow(c).getValue()-c.RHS) if c.Sense=='<' else max(0,c.RHS-m.getRow(c).getValue()) for c in m.getConstrs()]);ret['recomputed_objective']=cost.getValue()
 return ret

def solve(data):
 if "service_groups" in data:
  from duty_degradation import duty_solve
  return duty_solve(data)
 return solve_branch(data,'conditional_energy_repair')
if __name__=='__main__':
 import sys
 print(json.dumps(solve(json.load(open(sys.argv[1],encoding='utf-8'))),indent=2))

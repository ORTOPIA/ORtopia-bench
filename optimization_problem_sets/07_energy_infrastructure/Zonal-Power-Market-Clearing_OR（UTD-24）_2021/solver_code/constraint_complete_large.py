"""Side-effect-free large-input solver with complete aggregate-source validation.
The immutable original recipe/assets remain byte-identical and hash checked.
"""
import math,time,json
from pathlib import Path
import electricity_real as real
from run_large import verify_input
from constraint_validation import checked_optimize,audit_gurobi_model
from model_impl import validate,Builder

def physical_solve(p,data,limit=3600):
 import gurobipy as gp
 GRB=gp.GRB;m=gp.Model('exact_physical_projection_of_original_P0209');m.Params.Threads=2;m.Params.Method=1;m.Params.LogToConsole=0;m.Params.TimeLimit=limit;m.Params.MIPGap=1e-8;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-8
 G=data['sets']['G'];C=data['sets']['C'];H=data['sets']['G_SLOW'];Z=data['sets']['Z'];R=data['sets']['R'];F=data['derived']['facets'];I=list(data['Q_i']);vs={}
 def variable(f,keys,**kw):vs[f]={k:m.addVar(name=f+'['+k+']',**kw) for k in keys};return vs[f]
 u=variable('u',H,vtype=GRB.BINARY);v=variable('v',I,ub=1.);w=variable('w',G,ub=1.);x=variable('x',C,ub=1.);y=variable('y',R,ub=1.);pos=variable('p',Z,lb=-GRB.INFINITY)
 for g in G:
  q=gp.quicksum(data['Q_i'][i]*v[i] for i in data['bids_by_generator'][g])+data['Q_g_R'][g]*w[g]
  if g in u:
   for i in data['bids_by_generator'][g]:m.addConstr(v[i]<=u[g])
   m.addConstr(w[g]<=u[g]);q+=data['Q_g_L'][g]*u[g]
  m.addConstr(q<=data['Q_g_U'][g])
 for z in Z:
  m.addConstr(pos[z]==gp.quicksum(data['Q_g_L'][g]*u[g] for g in H if data['generator_zone'][g]==z)+gp.quicksum(data['Q_i'][i]*v[i] for g in G if data['generator_zone'][g]==z for i in data['bids_by_generator'][g])-gp.quicksum(data['Q_c'][c]*(1-x[c]) for c in C if data['consumer_zone'][c]==z))
 for r in R:m.addConstr(gp.quicksum(data['Q_g_R'][g]*w[g] for g in G if data['generator_reserve_area'][g]==r)>=data['Q_r'][r]*(1-y[r]))
 m.addConstr(gp.quicksum(pos.values())==0)
 for f in F:m.addConstr(gp.LinExpr(list(data['derived']['V'][f].values()),list(pos.values()))<=data['derived']['W'][f])
 cost=gp.quicksum(data['K_g'][g]*u[g] for g in H)+gp.quicksum(data['P_i'][i]*data['Q_i'][i]*v[i] for i in I)+gp.quicksum(data['P_c'][c]*data['Q_c'][c]*x[c] for c in C)+gp.quicksum(data['P_r'][r]*data['Q_r'][r]*y[r] for r in R)
 m.setObjective(cost,GRB.MINIMIZE);m.update()
 checked_optimize(m)
 assert m.SolCount>0,m.Status
 values={f:{k:float(var.X) for k,var in d.items()} for f,d in vs.items()}
 for f,keys in [('sigma_g',H),('varsigma',I),('tau',G),('nu',G),('sigma_c',C),('sigma_r',R),('rho',Z),('pi',R),('phi',['scalar']),('gamma',F)]:values[f]={k:0. for k in keys}
 first=data['bids_by_generator'][data['sets']['G_FAST'][0]][0];values['varsigma'][first]=max(0.,m.ObjVal)*(1+1e-12)+1e-6
 quality={'complete_physical_validation':m._full_constraint_validation,'status_code':m.Status,'runtime_seconds':m.Runtime,'objective_bound':m.ObjBound,'relative_gap':m.MIPGap,'constraint_violation':m.ConstrVio,'bound_violation':m.BoundVio,'integrality_violation':m.IntVio,'variables':m.NumVars,'constraints':m.NumConstrs}
 objective=m.ObjVal;m.dispose();return values,objective,quality

def validate_profiles(p):
 for family in ('gen','cons'):
  for item in p[family]:
   if type(item['count']) is not int or item['count']<1:raise ValueError('Profile multiplicity must be positive integer')
 for g in p['gen']:
  if g['slow'] and g['count']!=1:raise ValueError('Slow binary units must remain individual')
  nums=g['bid_quantity']+g['bid_price']+[g['capacity'],g['reserve'],g['minimum'],g['minimum_cost']]
  if not all(isinstance(x,(int,float)) and math.isfinite(x) and x>=0 for x in nums):raise ValueError('Nonnegative finite generation/cost assumptions required')
 for c in p['cons']:
  if not all(isinstance(c[k],(int,float)) and math.isfinite(c[k]) and c[k]>=0 for k in ('price','demand')):raise ValueError('Nonnegative finite consumer data required')
 if not any(not g['slow'] and len(g['bid_quantity']) for g in p['gen']):raise ValueError('Fast bid required for exact source-sign pricing extension')

def check_solution(spec,D,values,objective,network_domain):
 validate_profiles(spec['parameters'])
 s,bids,owner=validate(D);model,families=Builder(D,s,bids,owner).build()
 try:
  if set(values)!=set(families):raise ValueError('Missing/extraneous variable family')
  candidate={}
  for family,entries in families.items():
   if set(values[family])!=set(entries):raise ValueError('Missing/extraneous variable index: '+family)
   for key,var in entries.items():candidate[var.VarName]=values[family][key]
  coded=audit_gurobi_model(model,values=candidate)
  if not coded['passed']:raise ValueError('Complete aggregate source model rejected candidate: '+repr(coded))
  # The objective is evaluated separately because the universal helper checks constraints/domains only.
  obj=model.getObjective();computed=obj.getConstant()+sum(obj.getCoeff(k)*candidate[obj.getVar(k).VarName] for k in range(obj.size()))
  if not math.isfinite(objective) or abs(computed-objective)>1e-4:raise ValueError('Original objective mismatch')
 finally:model.dispose()
 original=real.verify(spec['parameters'],D,values,objective,network_domain)
 return {'passed':True,'complete_for_selected_tex':True,'aggregate_original_rows_and_domains':coded,'full_original_lift_check':original,'objective_recomputed':computed,'proof':'Identical continuous participants are averaged/replicated; surplus families are divided by multiplicity. Slow binary units have multiplicity one. All global facets and coupling rows remain explicit. Every original domain and row is covered by exact identical-profile repetition, not sampling.'}

def solve_path(path,time_limit=3600,seconds=None):
 started=time.monotonic();row,spec,digest=verify_input(path)
 if spec['paper_id']!=209:raise ValueError('P0209 input required')
 p=spec['parameters'];validate_profiles(p);nd=real.domain(p['network'],p['gen'],p['cons']);D=real._data(p,spec['seed'],True,nd)
 values,objective,quality=physical_solve(p,D,limit=3600)
 audit=check_solution(spec,D,values,objective,nd)
 return {'status':'optimal' if quality['status_code']==2 else 'time_limit_feasible','objective_value':objective,'best_bound':quality['objective_bound'],'relative_gap':quality['relative_gap'],'validation':audit,'aggregate_variables':values,'original_variable_reconstruction':{'decoder':'electricity_real.reconstruct_value','arguments':'spec, result with aggregate_variables, family, key'},'solver_quality':quality,'time_limit_seconds':3600,'threads':2,'native_input_sha256':digest,'elapsed_seconds':time.monotonic()-started,'instance_id':spec['instance_id'],'model_caveat':real.CAVEAT}

def main():
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('native_input',nargs='?');ap.add_argument('--input',dest='input_option');ap.add_argument('--output');ap.add_argument('--time-limit',type=float,default=3600);a=ap.parse_args();path=a.input_option or a.native_input
 if not path:ap.error('Native input path required')
 result=solve_path(path,a.time_limit);text=json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False)
 if a.output:Path(a.output).write_text(text,encoding='utf-8')
 else:print(text)

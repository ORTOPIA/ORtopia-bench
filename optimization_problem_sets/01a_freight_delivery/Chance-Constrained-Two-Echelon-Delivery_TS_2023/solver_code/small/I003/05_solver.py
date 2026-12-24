"""Full binary master for the customer-valuation-invariant domain of the printed (3)."""
from pathlib import Path
from fractions import Fraction
from math import ceil
import argparse
import hashlib
import json
import time
import gurobipy as gp
from gurobipy import GRB
from independent_check import audit_input
from columns import compile_data
def as_fraction(x):return Fraction(x['numerator'],x['denominator'])
def solve(raw,output,lp,wall_limit):
    begin=time.monotonic();data=json.loads(raw);C=data['network']['customers']
    b,guard=compile_data(data)
    data={**data,'derived':b,'valuation_guard':guard}
    audit_input(data)
    d=b['theta']*as_fraction(b['Q_bar']);mus=[as_fraction(b['customer_means'][i]) for i in C]
    if d<=0:raise ValueError('Positive denominator needed')
    rhs=ceil(sum(mus)/d)
    if any(ceil(len(C)*v/d)!=rhs for v in mus) or rhs!=data['valuation_guard']['certified_common_RHS']:raise ValueError('Unresolved printed bound for this input')
    keys=[t['id'] for t in b['tour_trees']]
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model('paper48_complete_master',env=env) as model:
            model.Params.Threads=1;model.Params.Seed=113;model.Params.TimeLimit=max(.001,wall_limit-(time.monotonic()-begin));model.Params.MIPGap=0;model.Params.MIPGapAbs=0
            dec=model.addVars(keys,vtype=GRB.BINARY,name='tree')
            model.setObjective(gp.quicksum(b['tour_tree_costs'][t]*dec[t] for t in keys),GRB.MINIMIZE)
            for i in C:
                model.addConstr(gp.quicksum(dec[t] for t in keys if b['customer_tour_incidence'][i][t])==1,name='cover_'+i)
            model.addConstr(gp.quicksum(dec[t] for t in keys)>=rhs,name='printed_row_common_numeric_value')
            model.update();model.write(str(lp));model.optimize()
            if model.Status!=GRB.OPTIMAL or not model.SolCount:raise RuntimeError('Master not proven optimal: '+str(model.Status))
            selected=[t for t in keys if dec[t].X>0.5]
            cost=sum(b['tour_tree_costs'][t] for t in selected)
            if abs(model.ObjVal-cost)>1e-8 or abs(model.ObjBound-cost)>1e-8:raise RuntimeError('Objective bound mismatch')
            if len(selected)<rhs or not all(sum(b['customer_tour_incidence'][i][t] for t in selected)==1 for i in C):raise RuntimeError('Invalid exact cover')
            result={'status':'OPTIMAL','backend':'gurobipy_complete_binary_master','instance_id':data['metadata']['instance_id'],'input_sha256':hashlib.sha256(raw).hexdigest(),
              'objective':cost,'native_objective':model.ObjVal,'native_best_bound':model.ObjBound,'native_status':model.Status,'optimality_gap':model.MIPGap,'selected_trees':selected,
              'variables':model.NumVars,'rows':model.NumConstrs,'nonzeros':model.NumNZs,'native_runtime_seconds':model.Runtime,'elapsed_seconds':time.monotonic()-begin,'native_optimizer_calls':1,
              'master_lp_sha256':hashlib.sha256(lp.read_bytes()).hexdigest(),'printed_rhs':rhs,'gurobi_version':list(gp.gurobi.version())}
            with output.open('x',encoding='utf8') as f:json.dump(result,f,indent=2)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--instance',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--lp',type=Path);ap.add_argument('--time-limit',type=float,default=3600);a=ap.parse_args()
    if not 0<a.time_limit<=3600:raise ValueError('Invalid wall budget')
    solve(a.instance.read_bytes(),a.output,a.lp or a.output.with_suffix('.lp'),a.time_limit)
if __name__=='__main__':main()

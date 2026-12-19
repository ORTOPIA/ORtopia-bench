"""Solve the complete registered inventory tree through its exact policy representation."""
from pathlib import Path
import json,time,hashlib,sys,argparse
import numpy as np
from inventory_constraints import check_policy,recipe_stream_digest,validate_input_assumptions
ROOT=Path(__file__).resolve().parents[3]/'large_scale_solver'
sys.path.insert(0,str(ROOT))
import inventory_real

def digest(path):
 h=hashlib.sha256()
 with Path(path).open('rb') as f:
  for b in iter(lambda:f.read(4*1024*1024),b''):h.update(b)
 return h.hexdigest()

def solve_path(path,seconds=3600):
 started=time.monotonic();deadline=started+3600;sha=digest(path);matches=[]
 for f in (ROOT/'instances').glob('P0082_R*.json'):
  s=json.loads(f.read_text('utf-8'))
  if s['native_input_sha256']==sha:matches.append(s)
 if len(matches)!=1:raise ValueError('Unknown or changed complete native input')
 spec=matches[0]
 for name in ['inventory_real.py','common.py','compact_data.py','retail_calibration.py']:
  if digest(ROOT/name)!=spec['generator_hashes'][name]:raise ValueError('Input-defining generator changed: '+name)
 audit=json.loads((ROOT/'audit'/('native_'+spec['instance_id']+'.json')).read_text('utf-8'))
 binding=recipe_stream_digest(spec['parameters'],inventory_real,deadline)
 if audit['sha256']!=sha or binding['decompressed_sha256']!=audit['decompressed_sha256'] or binding['decompressed_bytes']!=audit['decompressed_bytes'] or binding['nodes']!=audit['all_nodes_written_and_verified']:
  raise ValueError('Every-field native-to-recipe binding failed')
 p=spec['parameters'];c=p['calibration'];assumptions=validate_input_assumptions(p,inventory_real.header(p))
 # These conditions justify the original exact cheapest regular/emergency split.
 for regime in range(2):
  if any(ec<qc or qc<0 for ec,qc in zip(c['emergency_cost_gbp_per_batch'][regime],c['regular_order_cost_gbp_per_batch'][regime])):raise ValueError('Unsupported purchase cost ordering for exact Bellman algorithm')
 if time.monotonic()>=deadline:raise TimeoutError('No remaining budget for exact policy solve')
 objective,policy,values=inventory_real.dynamic_program(p)
 solution={'policy':policy.tolist(),'value_function':values.tolist(),'policy_axes':['week','observed_regime','previous_I0*(S+1)+previous_I1','new_I0,new_I1,regular_Q0,regular_Q1'],'decoder':'inventory_real.reconstruct_value; emergency=new_inventory-previous_inventory+demand-regular_order'}
 validation=check_policy(p,solution,objective)
 validation['native_input_sha256']=sha;validation['all_field_binding']=binding
 if time.monotonic()>deadline:raise TimeoutError('Complete solve/check exceeded3600 seconds')
 validation['input_assumptions']=assumptions
 return {'input_assumptions':assumptions,'status':'Optimal' if validation['passed'] else 'validation_failed' ,'objective_value':objective,'best_bound':objective,'gap':0.,'solution':solution,'verification':validation,'elapsed_seconds':time.monotonic()-started,'time_limit_seconds':3600,'method':'Exact finite-state Bellman recursion on all observed histories; complete native stream binding and all-state feasibility induction.','proof':'Integer fixed initial stock and integer Q/E imply integer stock; every possible end stock enumerated; nonnegative emergency-minus-regular savings give exact greedy capacity allocation; transition distribution depends on observed regime only.'}

def main():
 ap=argparse.ArgumentParser();ap.add_argument('instance');ap.add_argument('--output',required=True);ap.add_argument('--time-limit',type=float,default=3600);a=ap.parse_args()
 result=solve_path(a.instance,a.time_limit);Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False)+'\n',encoding='utf-8')
if __name__=='__main__':main()

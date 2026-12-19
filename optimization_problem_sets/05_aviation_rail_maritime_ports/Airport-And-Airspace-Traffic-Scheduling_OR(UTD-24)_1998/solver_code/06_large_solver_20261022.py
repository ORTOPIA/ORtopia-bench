"""Solve a registered large native input; validate every selected-model constraint group."""
from pathlib import Path
import sys, json, argparse, time
ROOT=Path(__file__).resolve().parents[3]/'large_scale_solver'
sys.path.insert(0,str(ROOT))
from common import sha
from operations_real import build
from operations_calibrated_solvers import solve_air, solve_jobshop
from complete_air_check import check_events

def solve_path(path,seconds=3600):
    path=Path(path).resolve();digest=sha(path);matches=[]
    for p in (ROOT/'instances').glob('P0071_R*.json'):
        s=json.loads(p.read_text('utf-8'))
        if s['native_input_sha256']==digest:matches.append(s)
    if len(matches)!=1:raise ValueError('Native input differs from the registered complete input')
    spec=matches[0]
    # The compact object is bound to the complete native JSON by the original
    # serialization audit, immutable generator code, all source assets and SHA.
    for name in ['common.py','compact_data.py','operations_sources.py','operations_real.py']:
        if sha(ROOT/name)!=spec['generator_hashes'][name]:raise ValueError('Input reconstruction source changed: '+name)
    for name,expected in spec['source_file_hashes'].items():
        if sha(ROOT/name)!=expected:raise ValueError('Source asset changed: '+name)
    audit=json.loads((ROOT/'audit'/('native_'+spec['instance_id']+'.json')).read_text('utf-8'))
    if not (audit['sha256']==digest and audit.get('all_serialized_fields_equal_generated_native_input') and audit['uncompressed_sha256']==spec['native_uncompressed_sha256']):
        raise ValueError('Missing complete native-to-compact binding')
    started=time.monotonic();data=build(spec);result=solve_air(data,spec['seed'],slot_minutes=spec['parameters'].get('slot_minutes',.5),seconds=max(.001,3600-(time.monotonic()-started)))
    validation=check_events(data,result['solution']['event_times'],result['objective_value'])
    result['verification']={'passed':validation['passed'],'all_tex_constraints':validation,'native_input_sha256':digest,'complete_native_data_binding_verified':True}
    if not validation['passed']:raise ValueError('Complete selected-model constraint check failed: '+str(validation))
    result['elapsed_seconds']=time.monotonic()-started
    result['time_limit_seconds']=3600
    return result

def main():
    ap=argparse.ArgumentParser();ap.add_argument('instance');ap.add_argument('--output',required=True);ap.add_argument('--time-limit',type=float,default=3600);a=ap.parse_args()
    result=solve_path(a.instance,a.time_limit);Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False)+'\n',encoding='utf-8')
if __name__=='__main__':main()

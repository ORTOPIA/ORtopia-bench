"""Fresh complete-model solution entry with no archive/result mutations."""
from pathlib import Path
import sys,json,time
LOCAL=Path(__file__).resolve().parent;ARCHIVE=LOCAL.parents[2]/'large_scale_solver'
sys.path.insert(0,str(ARCHIVE));sys.path.insert(0,str(LOCAL))
from threadpoolctl import threadpool_limits
_THREAD_LIMIT=threadpool_limits(limits=2)
from common import sha
from run_large import verify_input
from large_search import solve81 as search
from large_constraint_checker import check
RECIPE_HASHES={'P0081_R01': '849ef81d2a9f300bfa6585170cd0dcdabbcebc6d9ee066c339330fa2c483b735', 'P0081_R02': '9db03e36d8a82098dbabcb96cf7cee42e887996304b6dd2726fc35ddd245c253'}

def validated_recipe(path):
    row,spec,digest=verify_input(path)
    if spec['paper_id']!=81 or spec['instance_id'] not in RECIPE_HASHES:
        raise ValueError('Wrong problem or unregistered recipe')
    if sha(ARCHIVE/row['recipe'])!=RECIPE_HASHES[spec['instance_id']]:raise ValueError('Source-bound build recipe changed')
    return spec,digest

def build_data(spec):
    import geographic_calibration as generation
    previous=generation.provenance
    try:
        generation.provenance=lambda *args,**kwargs:None
        return generation.build81(spec)
    finally:generation.provenance=previous

def solve(path):
    started=time.monotonic();spec,digest=validated_recipe(path);data=build_data(spec)
    result=search(spec,data);result['validation']=check(data,result,spec)
    if not result['validation']['passed']:raise ValueError('Current complete TeX constraint check failed')
    result['best_bound']=result['lower_bound']
    result.update(instance_id=spec['instance_id'],paper_id=spec['paper_id'],time_limit_seconds=3600,threads=2,
        elapsed_seconds=time.monotonic()-started,native_input_sha256=digest,build_recipe_sha256=RECIPE_HASHES[spec['instance_id']],
        original_variables=spec['expanded_model_counts']['variables'],original_linear_constraints=spec['expanded_model_counts']['linear_constraints'],
        full_original_matrix_materialized=False)
    return result

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--input',required=True);ap.add_argument('--output',required=True);args=ap.parse_args()
    answer=solve(args.input);Path(args.output).write_text(json.dumps(answer,ensure_ascii=False,indent=2,allow_nan=False),encoding='utf-8')

"""Fresh complete-model solution entry with no archive/result mutations."""
from pathlib import Path
import sys,json,time
LOCAL=Path(__file__).resolve().parent;ARCHIVE=LOCAL.parents[2]/'large_scale_solver'
sys.path.insert(0,str(ARCHIVE));sys.path.insert(0,str(LOCAL))
from threadpoolctl import threadpool_limits
_THREAD_LIMIT=threadpool_limits(limits=2)
from common import sha
from run_large import verify_input
from large_search import solve85 as search
from large_constraint_checker import check
RECIPE_HASHES={'P0085_R01': 'efd2a98c69eef579b44bb43b515e71a838f6875c99e67241f31f4f384cbdc50e', 'P0085_R02': '1fcc480f4c9cbf08c241beceab72e11b7e520d513fba18866f299c3d0b2e6fe5'}

def validated_recipe(path):
    row,spec,digest=verify_input(path)
    if spec['paper_id']!=85 or spec['instance_id'] not in RECIPE_HASHES:
        raise ValueError('Wrong problem or unregistered recipe')
    if sha(ARCHIVE/row['recipe'])!=RECIPE_HASHES[spec['instance_id']]:raise ValueError('Source-bound build recipe changed')
    return spec,digest

def build_data(spec):
    import geographic_calibration as generation
    previous=generation.provenance
    try:
        generation.provenance=lambda *args,**kwargs:None
        return generation.build85(spec)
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

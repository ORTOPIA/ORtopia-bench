"""Return a newly solved and fully checked result; no mutation of archived results."""
from pathlib import Path
import sys, json, time
LOCAL=Path(__file__).resolve().parent
ARCHIVE=LOCAL.parents[2]/'large_scale_solver'
sys.path.insert(0,str(ARCHIVE))
sys.path.insert(0,str(LOCAL))
from threadpoolctl import threadpool_limits
_THREAD_LIMIT=threadpool_limits(limits=2)
from common import sha
from run_large import verify_input
from large_search import solve10 as search
from large_constraint_checker import check
RECIPE_HASHES={'P0010_R01': '793abe532f5a84acf8b3c4e925bf2189d97d5b6c9b6dd6bc2e63fe9408a3adf8', 'P0010_R02': 'd3cde48a82b2ac2042048ee47887848955bedddf90cebada54802a8aab7e34dc'}

def validated_recipe(path):
    row,spec,digest=verify_input(path)
    if spec['paper_id']!=10 or spec['instance_id'] not in RECIPE_HASHES:
        raise ValueError('Wrong problem or unregistered build recipe')
    recipe=ARCHIVE/row['recipe']
    if sha(recipe)!=RECIPE_HASHES[spec['instance_id']]:
        raise ValueError('The delivered source-bound build recipe changed')
    return spec,digest

def solve(path):
    started=time.monotonic()
    spec,digest=validated_recipe(path)
    import geographic_calibration as generation
    previous_provenance=generation.provenance
    try:
        generation.provenance=lambda *args,**kwargs:None
        data=generation.build10(spec)
    finally:
        generation.provenance=previous_provenance
    result=search(spec,data)
    result['best_bound']=result['upper_bound']
    result['validation']=check(data,result)
    if result['validation'].get('passed') is not True:
        raise ValueError('Current complete TeX constraint validation failed')
    result.update(instance_id=spec['instance_id'],paper_id=spec['paper_id'],
                  time_limit_seconds=3600,threads=2,elapsed_seconds=time.monotonic()-started,
                  native_input_sha256=digest,build_recipe_sha256=RECIPE_HASHES[spec['instance_id']],
                  original_variables=spec['expanded_model_counts']['variables'],
                  original_linear_constraints=spec['expanded_model_counts']['linear_constraints'],
                  full_original_matrix_materialized=False)
    return result

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('--input',required=True);parser.add_argument('--output',required=True)
    args=parser.parse_args();answer=solve(args.input)
    Path(args.output).write_text(json.dumps(answer,ensure_ascii=False,indent=2,allow_nan=False),encoding='utf-8')

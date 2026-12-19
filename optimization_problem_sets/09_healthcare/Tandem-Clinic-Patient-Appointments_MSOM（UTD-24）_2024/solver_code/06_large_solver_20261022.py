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
from large_search import solve as search
from large_constraint_checker import check
RECIPE_HASHES={'P0001_R01': 'f3ee14732c9b361f2c9cf6bce4c28235799b0fec23eb709c951821fe69db0cc0', 'P0001_R02': 'ba1633ec8eff87db18abb0ddbcdb49ef03c134486e2a5e5a9209722c7bad777f'}

def validated_recipe(path):
    row,spec,digest=verify_input(path)
    if spec['paper_id']!=1 or spec['instance_id'] not in RECIPE_HASHES:
        raise ValueError('Wrong problem or unregistered build recipe')
    recipe=ARCHIVE/row['recipe']
    if sha(recipe)!=RECIPE_HASHES[spec['instance_id']]:
        raise ValueError('The delivered source-bound build recipe changed')
    return spec,digest

def solve(path):
    started=time.monotonic()
    spec,digest=validated_recipe(path)
    result=search(spec, seconds=3600)
    result['validation']=check(spec,result)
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

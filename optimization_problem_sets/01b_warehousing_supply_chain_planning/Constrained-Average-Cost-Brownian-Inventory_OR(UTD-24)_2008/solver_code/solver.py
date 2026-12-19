"""Solve a Brownian inventory benchmark input without using its archived solutions."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

METHODS=Path(__file__).resolve().parent/'methods'
sys.path.insert(0,str(METHODS))
sys.path.insert(0,str(METHODS/'continuous'))


def published(grid=None,continuous=None):
    row=grid if grid is not None else continuous
    if grid is not None:
        variables=dict(**row['original_feasible_policy'],grid_index=row['selected_index'])
        value=dict(interval=row['original_policy_cost_interval'])
        target='grid'
        status='OPTIMAL_POLICY'
        value_type='grid_optimal_cost_interval'
    else:
        variables=dict(row['reference_policy'])
        value=dict(interval=row['reference_cost_interval'],
                   continuous_optimum_interval=[row['original_lower_bound'],row['original_upper_bound']],
                   absolute_gap_upper=row['optimal_policy_gap_upper'])
        target='continuous'
        status=row['status']
        value_type='continuous_policy_cost_interval'
    answer=dict(instance_id=row['instance_id'],status=status,objective_value=None,
                variables=variables,reference_evaluation=dict(value_type=value_type,value=value,value_scope=target),
                solver_metadata=dict(instance_sha256=row['instance_sha256']))
    if continuous is not None:
        answer['certificate']=row['original_optimum_certificate']
    return answer


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--instance-file','--instance',type=Path,required=True)
    cli.add_argument('--output',type=Path,required=True)
    cli.add_argument('--target',choices=('grid','continuous'),default='grid')
    cli.add_argument('--gurobi',action=argparse.BooleanOptionalAction,default=True,
                     help='Use the complete sparse LP for the grid or its exact block elimination.')
    cli.add_argument('--time-limit',type=float,default=3600,help='Gurobi time limit for the grid LP, in seconds.')
    opts=cli.parse_args()
    if opts.output.resolve()==opts.instance_file.resolve():
        cli.error('Input and output paths must differ')
    if opts.target=='grid':
        from finite_solver import solve
        result=solve(opts.instance_file,opts.gurobi,opts.time_limit)
        if opts.gurobi and result['gurobi']['status']!=2:
            raise RuntimeError('Native grid LP did not reach optimality')
        answer=published(grid=result)
    else:
        from continuous_solver import worker
        answer=published(continuous=worker(opts.instance_file,False))
    opts.output.parent.mkdir(parents=True,exist_ok=True)
    opts.output.write_text(json.dumps(answer,ensure_ascii=False,indent=2,allow_nan=False)+'\n',encoding='utf8')


if __name__=='__main__':
    main()

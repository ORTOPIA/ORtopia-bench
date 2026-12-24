"""Solve the user-selected mobile parcel locker problem, including location selection and routing."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from locker_locations import upstream
from route_dp import solve


def json_number(x):
    if isinstance(x,Fraction):
        return int(x) if x.denominator==1 else str(x)
    raise TypeError(f'Unsupported value: {type(x).__name__}')


def solve_instance(raw):
    data=json.loads(raw)
    if data.get('mathematical_model_sha256')!='cf32ed5513e99b461600f16f9ade793249be698430278e7a52fb67ad17b6a993':
        raise ValueError('Input belongs to a different mathematical model')
    derived,location_proof,service,demand,windows,distance=upstream(
        data,sorted(data['sets']['N']),sorted(data['sets']['M']))
    routes=solve(data,derived,service,demand,windows,distance)
    return dict(instance_id=data['instance_id'],status='globally_optimal_approved_chronological_routes',
                input_sha256=sha256(raw).hexdigest(),location_and_tasks=derived,
                location_certificate=location_proof,**routes)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--instance',required=True,type=Path)
    cli.add_argument('--output',required=True,type=Path)
    args=cli.parse_args()
    answer=solve_instance(args.instance.read_bytes())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(answer,indent=2,default=json_number)+'\n',encoding='utf8')

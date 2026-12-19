"""Reproduce finite rolling-horizon test drives for the sampled vehicle controller."""
import argparse
import json
from pathlib import Path
from time import monotonic
from rolling18 import derive, read, rollout, write

def cruise_case(name,horizon,seed):
    from fractions import Fraction as F
    from snapshot_generator import instance,encode
    d=instance(name,8,seed)
    H=horizon
    dt=d['dt']
    pos,speed=d['nominal_state']
    leader=[pos+d['l']+d['h']*speed,speed]
    w2=d['tube']['half_widths'][1]
    w1=2*w2
    d['tube']['half_widths']=[w1,w2]
    d['H']=H
    d['metadata']['scale']=H
    d['actual_state']=[pos+w1/2,speed-w1/2]
    d['actual_state_bounds']=[[pos-1-w1-w2,pos+2*H*dt*speed+1+w1+w2],[speed-1-w1-2*w2,speed+1+w1+2*w2]]
    support=w1+4*w2
    d['actual_input']=[-support-w2/8,support+w2/8]
    for k in ('generation_witness','primitive_sha256','neighbor_assumed_state'):
        d.pop(k,None)
    d.update(trajectory_encoding='constant_speed_tube_v1',own_assumed_state={'motion':'constant_velocity','origin':d['nominal_state']},
             own_assumed_input=0,neighbor_assumed_slide=0,finite_test_drive={'steps':H,'leader_origin':leader,'leader_motion':'constant_velocity'})
    return encode(d)


def generate(output):
    from snapshot_generator import IDS, instance, encode
    for name,horizon,seed in IDS:
        # The original file serialization uses rational strings for nonscalar
        # and integer-valued Fractions alike. Maintain the same primitives.
        if name.startswith('large_'):
            H=1000000+(int(name[-2:])-1)*100
            write(output/'large'/(name+'.json'),cruise_case(name,H,seed))
            continue
        base=json.loads(json.dumps(encode(instance(name,horizon,seed)),sort_keys=True))
        case=derive(base)
        for field in ('generation_witness','tube_witness','primitive_sha256'):
            case.pop(field,None)
        case['finite_test_drive'].pop('witness_span_fraction_of_nominal_position_box',None)
        write(output/name.partition('_')[0]/(name+'.json'),case)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    if Path(__file__).name=='04_instance_generator.py':
        parser.add_argument('--output-dir',type=Path,required=True);generate(parser.parse_args().output_dir)
    else:
        parser.add_argument('--instance',type=Path,required=True)
        parser.add_argument('--output',type=Path,required=True)
        parser.add_argument('--time-limit',type=float,default=3600)
        from check_rolling18 import verify_case
        a=parser.parse_args()
        started=monotonic()
        data=read(a.instance)
        if data.get('trajectory_encoding')=='constant_speed_tube_v1':
            from rolling18 import cruise_result
            write(a.output,cruise_result(data,a.time_limit-(monotonic()-started)))
            raise SystemExit(0)
        result=rollout(data,a.time_limit)
        proof=verify_case(data,result,a.time_limit-(monotonic()-started))
        result.update(status='finite_closed_loop_with_certified_local_optima',
            objective={'per_window_lower_upper':proof['certificates']},
            scope='H executed controller steps and H full prediction SOCPs; no centralized trajectory objective.')
        write(a.output,result)

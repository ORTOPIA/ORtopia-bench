"""Run both printed dispatch signs and both meanings of the relocation integer domain."""
import argparse
import json
from pathlib import Path
from event43 import World
from publication_check import supply_roots, encode_trace
from check_events43 import verify


def output(case,trajectories,checks):
    return dict(instance_id=case,status='completed_source_incremental_dispatch_policy',
        objective={key:[v.get('objective') for v in checks[key]['verified_relocations']] for key in trajectories},
        policy_scope='Every source Eq. (1) incremental-dispatch branch served every admitted user. Transit stages, physical service, and each source relocation optimum are reported; this policy has no single all-horizon objective.',
        sources={k:{'complete':checks[k]['completed'],'served':r['served_original'],'ordinary':r['scheduled_original'],
            'physical_rides':checks[k]['rides_checked'],'trains':len(r['train_segments']),'relocation_calls':len(r['relocations']),
            'last_arrival':r['maximum_completion_time'],'halt':r['halt']} for k,r in trajectories.items()})


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--time-limit',type=int,default=3600);a=p.parse_args()
    if not 0<a.time_limit<=3600:p.error('time limit must be in (0,3600]')
    d=supply_roots(json.loads(a.instance.read_bytes()));trajectories={};checks={}
    a.output.parent.mkdir(parents=True,exist_ok=True)
    for sign in (1,-1):
        for floor in (0,1):
            key=f'sign{sign}_w{floor}';row=json.loads(json.dumps(World(d,sign,floor).run(),default=str))
            checks[key]=verify(d,row);trajectories[key]=row

    result=output(d['instance_id'],trajectories,checks)
    result['trajectories']={key:encode_trace(row) for key,row in trajectories.items()}
    a.output.write_text(json.dumps(result,indent=2)+'\n','utf8')

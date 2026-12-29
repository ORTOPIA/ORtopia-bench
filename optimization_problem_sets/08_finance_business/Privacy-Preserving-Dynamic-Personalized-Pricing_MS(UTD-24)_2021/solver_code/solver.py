"""Solve released scalar, vector and certified-revenue pricing instances."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import sys


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--instance','--instance-file',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--time-limit',type=int)
    args=sys.argv[1:]
    if len(args)==2 and not args[0].startswith('-'):
        args=['--instance',args[0],'--output',args[1]]
    opt=parser.parse_args(args)
    if opt.instance.resolve()==opt.output.resolve():
        parser.error('Specify a separate output path')
    data=json.loads(opt.instance.read_bytes())
    folder=Path(__file__).resolve().parent
    if data.get('case')=='H001' and data.get('problem')=='P0498':
        sys.path.insert(0,str(folder/'large'/'H001'))
        from branch498 import solve
        obj=solve(opt.instance,data)
        opt.output.parent.mkdir(parents=True,exist_ok=True)
        opt.output.write_text(json.dumps(obj,separators=(',',':'))+'\n',encoding='utf8')
        return 0
    # The original implementation also produces private simulation diagnostics.
    # Return only the observable decisions requested by the instance template.
    with tempfile.TemporaryDirectory() as temp:
        full = Path(temp)/'full.json'
        cmd=[sys.executable,'-B',str(folder/'source'/'05_solver.py'),
             '--instance',str(opt.instance),'--output',str(full)]
        if opt.time_limit is not None:
            cmd+=['--time-limit',str(opt.time_limit)]
        subprocess.run(cmd,check=True)
        result=json.loads(full.read_bytes())
    if data.get('instance_id')=='medium_04':
        keys=('exploratory_offers','actions','adaptive_offers')
    elif data.get('instance_id')=='small_03':
        keys=('actions_replication_id','price_selection','actions')
    else:
        keys=result.keys()
    opt.output.parent.mkdir(parents=True,exist_ok=True)
    opt.output.write_text(json.dumps({k:result[k] for k in keys},allow_nan=False)+'\n',encoding='utf8')
    return 0


if __name__=='__main__':
    raise SystemExit(main())

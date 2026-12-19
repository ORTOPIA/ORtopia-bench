"""Read the actual complete native input; solve and validate the original arc model."""
from pathlib import Path
import json,gzip,time,hashlib,argparse
from large_relay_solver import solve164
from large_relay_constraints import validate_input,check_solution
ROOT=Path(__file__).resolve().parents[3]/'large_scale_solver'
def solve_path(path,seconds=3600):
 started=time.monotonic();path=Path(path);digest=hashlib.sha256()
 with path.open('rb') as handle:
  for block in iter(lambda:handle.read(4*1024*1024),b''):digest.update(block)
 matches=[]
 for f in (ROOT/'instances').glob('P0164_R*.json'):
  spec=json.loads(f.read_text('utf-8'))
  if spec['native_input_sha256']==digest.hexdigest():matches.append(spec)
 if len(matches)!=1:raise ValueError('Unknown or changed complete native input')
 with gzip.open(path,'rt',encoding='utf-8') if path.suffix=='.gz' else path.open(encoding='utf-8') as handle:data=json.load(handle)
 validate_input(data)
 remaining=3600-(time.monotonic()-started)
 if remaining<=0:raise TimeoutError('Input verification exhausted3600 seconds')
 result=solve164(matches[0],data,limit=remaining)
 report=check_solution(data,result['solution'],result['objective_value'])
 result['verification']=report
 result['verification']['native_input_sha256']=digest.hexdigest()
 if not report['passed']:result['status']='validation_failed'
 result['time_limit_seconds']=3600;result['elapsed_seconds']=time.monotonic()-started
 return result

def main():
 ap=argparse.ArgumentParser();ap.add_argument('instance');ap.add_argument('--output',required=True);ap.add_argument('--time-limit',type=float,default=3600);args=ap.parse_args()
 out=solve_path(args.instance,args.time_limit);Path(args.output).write_text(json.dumps(out,ensure_ascii=False,indent=2,allow_nan=False)+'\n',encoding='utf-8')
if __name__=='__main__':main()

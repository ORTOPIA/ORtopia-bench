"""Emit a standard SolutionRecord from the retained paper-53 workload certificate."""
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

CORE_HASH='1c1b4bc6445865ef30e97de67a2db462ef944214426d797cc83d38423ed94de0'
def solve_stationary_balances(d, rotation, mu, gamma, offset, positive_workload, budget):
    """Solve for mean queue and centered service occupancy of all classes together."""
    import gurobipy as gp
    import numpy as np

    classes = np.arange(d, dtype=np.int32)
    # Units are d times the physical means. This keeps typical coefficients O(1).
    drift = ((classes.astype(np.int64) + rotation) % d * 2 + 1) * (offset/d)
    service_total = d * (offset - gamma*positive_workload)/mu
    indices = np.empty(3*d, dtype=np.int32)
    indices[:d] = classes
    indices[d::2], indices[d+1::2] = classes, d
    pointers = np.concatenate((classes, d + 2*np.arange(d+1, dtype=np.int32)))
    values = np.ones(3*d)
    values[:d], values[d::2] = gamma, mu
    if budget <= 0:
        raise TimeoutError("No remaining time for the stationary class balances")
    with gp.Env(params={"OutputFlag": 0}) as env, gp.loadModel(
        env=env, numvars=2*d, numconstrs=d+1, modelsense=gp.GRB.MINIMIZE,
        lb=np.concatenate((np.zeros(d),np.full(d,-gp.GRB.INFINITY))),
        constr_csc=(values,indices,pointers), rhs=np.append(drift,service_total),
        sense=np.full(d+1,b"="), qobj_coo=(np.ones(d),(classes,classes))
    ) as model:
        model.Params.TimeLimit = budget
        model.Params.Threads = 1
        model.Params.Method = 2
        model.Params.BarConvTol = 1e-10
        model.optimize()
        if model.Status != gp.GRB.OPTIMAL:
            raise ValueError(f"Stationary balance QP returned {model.Status}")
        queue, service = np.split(np.asarray(model.getAttr("X")),2)
        balance_error = np.max(np.abs(gamma*queue + mu*service - drift))
        share_error = np.max(np.abs(queue-positive_workload))
        if (balance_error > 2e-7 or share_error > 2e-7
                or abs(service.sum()-service_total) > 2e-7*max(1,abs(service_total))
                or abs(model.ObjVal-d*positive_workload**2)>2e-7*max(1,model.ObjVal)):
            raise ValueError("QP disagrees with the stationary diffusion and simplex certificate")
        return dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,
                    quadratic_terms=model.NumQNZs,raw_status=model.Status,native_runtime=model.Runtime,
                    positive_workload_mean=positive_workload,centered_service_mean=service_total/d,
                    max_class_balance_residual=float(balance_error),max_scaled_queue_error=float(share_error),
                    sum_scaled_squared_mean_queues=model.ObjVal)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--instance',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--time-limit',type=int,default=3600)
    parser.add_argument('--validate-only',action='store_true')
    args=parser.parse_args()
    if args.time_limit<1:parser.error('positive wall-clock allowance required')
    core=Path(__file__).resolve().parent/'artifacts/diffusion_backend.py'
    if hashlib.sha256(core.read_bytes()).hexdigest()!=CORE_HASH:raise ValueError('Reviewed workload backend changed')
    raw=args.instance.read_bytes();ident=json.loads(raw).get('metadata',{}).get('instance_id',args.instance.stem)
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as temporary:
        tmp=Path(temporary);inp=tmp/'input.json';dst=tmp/'certificate.json';inp.write_bytes(raw)
        command=[sys.executable,'-I','-S','-B',str(core),'--instance',str(inp),'--output',str(dst),'--time-limit',str(args.time_limit)]
        if args.validate_only:command.append('--validate-only')
        try:
            process=subprocess.run(command,stdin=subprocess.DEVNULL,capture_output=True,timeout=args.time_limit,check=False)
            certificate=json.loads(dst.read_bytes())
            if (process.returncode==0)!=(certificate.get('status') in ('optimal','valid')):
                raise ValueError('Analytic evaluator exit status disagrees with its certificate')
        except subprocess.TimeoutExpired:
            certificate={'status':'time_limit','reason':'Analytic evaluator reached its process wall-clock limit'}
        elapsed=time.monotonic()-start
    state=certificate['status'];valid=state in ('optimal','valid')
    if valid and certificate.get('execution_binding')!={'input_sha256':hashlib.sha256(raw).hexdigest(),'backend_sha256':CORE_HASH}:
        raise ValueError('Evaluator returned another source or input')
    if args.validate_only:
        result=certificate
    else:
        solved=state=='optimal' and certificate.get('numerical',{}).get('status')=='approximate'
        valid=solved
        result={'instance_id':ident,'status':'OPTIMAL' if solved else 'TIME_LIMIT' if state=='time_limit' else 'ERROR',
            'objective_value':certificate.get('numerical',{}).get('objective'),
            'variables':{'U':certificate['optimal_policy']} if solved else None,'runtime_seconds':elapsed,'mip_gap':None,
            'solver_metadata':{'method':'analytic ergodic workload reduction','exact_paper_model':True,
                'objective_display':'numerical quadrature; exact objective expression in analytic_certificate.exact',
                'scope':'Pinned common stationary-average service and patience family; all admissible controls.',
                'gurobi_native_calls':0,'backend_sha256':CORE_HASH,'input_sha256':hashlib.sha256(raw).hexdigest(),
                'adapter_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'analytic_certificate':certificate},
            'error':None if solved or state=='time_limit' else certificate.get('reason','Source evaluator returned '+state)}
    if not args.validate_only and valid and 'mean_positive_workload' in certificate['numerical']:
        data=json.loads(raw)
        profile=data['rate_profile']
        result['solver_metadata']['stationary_balance_qp']=solve_stationary_balances(
            data['d'],profile['rotation'],float(profile['mu']),float(profile['gamma']),
            float(profile['workload_offset']),certificate['numerical']['mean_positive_workload'],
            args.time_limit-(time.monotonic()-start))
        result['solver_metadata']['gurobi_native_calls']=1
        result['runtime_seconds']=time.monotonic()-start
    args.output.write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False)+'\n',encoding='utf8')
    return 0 if valid else 2
if __name__=='__main__':raise SystemExit(main())

"""Solve the finite-band occupation LP with Gurobi and its regenerative decomposition."""
import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
from tempfile import NamedTemporaryFile
from time import perf_counter

import numpy as np
from grid import blocks, coefficients, coordinates, read


def native(N,objs,entries,seconds):
    import gurobipy as gp
    from gurobipy import GRB
    # Column for either boundary hit has its own balance and the common clock.
    idx=np.empty(4*N,dtype=np.int32)
    idx[::4]=idx[2::4]=np.arange(N,dtype=np.int32)
    idx[1::4]=idx[3::4]=N
    ptr=np.arange(0,4*N+1,2,dtype=np.int32)
    rhs=np.zeros(N+1)
    rhs[-1]=1
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.start()
        started=perf_counter()
        with gp.loadModel(env=env,numvars=2*N,numconstrs=N+1,obj=objs,
                          constr_csc=(entries,idx,ptr),sense=np.full(N+1,b'=',dtype='S1'),rhs=rhs) as model:
            model.Params.Method=1
            model.Params.Threads=1
            model.Params.TimeLimit=seconds
            model.Params.SoftMemLimit=1.8
            model.Params.FeasibilityTol=1e-9
            model.Params.OptimalityTol=1e-9
            model.optimize()
            r=dict(version=list(gp.gurobi.version()),status=int(model.Status),
                   status_name={2:'OPTIMAL',9:'TIME_LIMIT',17:'MEM_LIMIT'}.get(model.Status,str(model.Status)),
                   variable_count=model.NumVars,row_count=model.NumConstrs,nonzeros=model.NumNZs,
                   solver_seconds=model.Runtime,loading_and_solving_seconds=perf_counter()-started,
                   maximum_solver_memory_GB=model.MaxMemUsed)
            if model.SolCount:
                r.update(objective=model.ObjVal,reported_constraint_violation=model.ConstrVio)
            return r


def solve(path,with_gurobi,seconds):
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent/'continuous'))
    from band_math.brownian_band_certificate import objective,outward
    raw,p,n=read(path)
    N=raw['grid']['distinct_feasible_policies']
    started=perf_counter()
    if with_gurobi:
        objs=np.empty(2*N)
        entries=np.empty(4*N)
    offset=0
    best=None
    for i,q,j,k in blocks(p,n):
        up,down,t0,tS,c0,cS=coefficients(p,n,q,j,k)
        clock=down*t0+up*tS
        candidate=(down*c0+up*cS)/clock
        winner=int(np.argmin(candidate))
        point=(float(candidate[winner]),i,int(j[winner]),int(k[winner]))
        if best is None or point<best:
            best=point
            rates=float(down[winner]/clock[winner]),float(up[winner]/clock[winner])
        end=offset+len(j)
        if with_gurobi:
            segment=entries[4*offset:4*end].reshape(-1,4)
            segment[:,0],segment[:,1],segment[:,2],segment[:,3]=up,t0,-down,tS
            segment=objs[2*offset:2*end].reshape(-1,2)
            segment[:,0],segment[:,1]=c0,cS
        offset=end
    if offset!=N or raw['grid']['occupation_variables']!=2*N or raw['grid']['structural_equalities']!=N+1:
        raise ValueError('Declared dimensions disagree with the enumerated policies')
    gridcost,i,j,k=best
    q,Q,S=coordinates(p,n,i,j,k)
    interval,bits=objective(*(p[x] for x in ('mu','sigma_squared','h','K','k','L','ell')),
                            q,Q,S,capacity=p['M'],up=p['u'],down=p['d'],tolerance='1e-19')
    value=outward(interval,10**19)
    result=dict(instance_id=raw['metadata']['instance_id'],instance_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                method='Eliminate the two nonnegative exit-event rates with each band balance; minimize their cost per normalized unit time over all distinct feasible bands.',
                grid=raw['grid'], selected_index={'i':i,'j':j,'k':k},
                original_feasible_policy=dict(q=str(q),Q=str(Q),S=str(S)),
                sparse_occupation_solution={'nonzero_band':[i,j,k],'other_event_rates':0,
                       'lower_hit_rate_approx':rates[0],'upper_hit_rate_approx':rates[1],
                       'exact_rates':'Let D=b*Tq+a*TQ; lower=b/D and upper=a/D, where a=Pq(hit S), b=PQ(hit 0).'},
                original_policy_cost_interval=[str(value.lo),str(value.hi)],original_cost_precision_bits=bits,
                objective_value=float((value.lo+value.hi)/2),renewal_enumeration_objective=gridcost,
                enumeration_seconds=perf_counter()-started)
    if with_gurobi:
        result['gurobi']=native(N,objs,entries,seconds)
    result['wall_seconds']=perf_counter()-started
    return result


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--instance',type=Path,required=True)
    cli.add_argument('--output',type=Path,required=True)
    cli.add_argument('--gurobi',action=argparse.BooleanOptionalAction,default=True,
                     help='Solve the complete sparse model with Gurobi (default). --no-gurobi uses the block elimination only.')
    cli.add_argument('--time-limit',type=float,default=120)
    args=cli.parse_args()
    out=solve(args.instance,args.gurobi,args.time_limit)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with NamedTemporaryFile('w',dir=args.output.parent,delete=False,encoding='utf8') as f:
        name=Path(f.name)
        f.write(json.dumps(out,indent=2,allow_nan=False)+'\n')
    name.replace(args.output)
    print(out['instance_id'],out['grid']['distinct_feasible_policies'],out['objective_value'],
          out.get('gurobi',{}).get('status_name','enumerated'),out['wall_seconds'],flush=True)

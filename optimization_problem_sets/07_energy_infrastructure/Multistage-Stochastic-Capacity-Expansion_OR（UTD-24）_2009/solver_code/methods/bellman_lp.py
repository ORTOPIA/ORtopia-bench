"""Build a Bellman LP from site data; recover an original binary policy from its Gurobi dual."""
import argparse
import base64
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from time import perf_counter

import gurobipy as gp
import numpy as np
from gurobipy import GRB

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
FIELDS=('demand','productive_cost','fallback_cost','expansion_cost')


def matrix(instance):
    depth=instance['stages']
    sizes=[(1<<j)*(j+1) for j in range(depth)]
    offsets=np.cumsum([0]+sizes,dtype=np.int64)
    N=int(offsets[-1])
    counts=np.empty(N,dtype=np.int32)
    rhs=np.empty(2*N)
    for level,stage in enumerate(instance['levels']):
        t=level+1
        width=1<<level
        left,right=offsets[level:level+2]
        if any(len(stage[k])!=width for k in FIELDS):
            raise ValueError('Invalid number of stage entries')
        k=np.arange(t)
        counts[left:right]=np.tile(2+(k>0).astype(int)+(k<level).astype(int),width)
        d,a,b,c=(np.asarray(stage[n],dtype=np.int64)[:,None] for n in FIELDS)
        rows=rhs[2*left:2*right].reshape(width,t,2)
        rows[:,:,0]=a*d+(b-a)*np.maximum(d-k,0)
        rows[:,:,1]=a*d+(b-a)*np.maximum(d-k-1,0)+c
    ptr=np.empty(N+1,dtype=np.int32)
    ptr[0]=0
    np.cumsum(counts,out=ptr[1:])
    idx=np.empty(ptr[-1],dtype=np.int32)
    data=np.empty(ptr[-1])
    for level in range(depth):
        t=level+1
        left,right=offsets[level:level+2]
        state=np.arange(left,right,dtype=np.int32)
        at=ptr[state].copy()
        if level:
            k=(state-left)%t
            parent=offsets[level-1]+((state-left)//t//2)*level
            take=k>0
            idx[at[take]]=2*(parent[take]+k[take]-1)+1
            data[at[take]]=-.5
            at+=take
            skip=k<level
            idx[at[skip]]=2*(parent[skip]+k[skip])
            data[at[skip]]=-.5
            at+=skip
        idx[at]=2*state
        idx[at+1]=2*state+1
        data[at]=data[at+1]=1.
    return offsets,(data,idx,ptr),rhs


def recover(instance,offsets,dual):
    """Select a positive-occupancy action at each reached state; replay original grants and service."""
    depth=instance['stages']
    denominator=1<<(depth-1)
    previous=np.zeros(1,dtype=np.int64)
    actions=[]
    total=0
    least_mass=1.
    for level,stage in enumerate(instance['levels']):
        width=1<<level
        state=offsets[level]+np.arange(width)*(level+1)+previous
        skip=dual[2*state]
        take=dual[2*state+1]
        action=(take>skip).astype(np.uint8)
        mass=np.maximum(skip,take)
        if np.any(mass<=0):
            raise ArithmeticError('Reached state has no positive dual flow')
        least_mass=min(least_mass,float(min(mass)))
        d,a,b,c=(np.asarray(stage[k],dtype=np.int64) for k in FIELDS)
        production=np.minimum(d,previous+action)
        if np.any(production<0) or np.any(production>d) or np.any(production>previous+action):
            raise ArithmeticError('Original capacity or demand fails')
        total+=int((production*a+(d-production)*b+action*c).sum())*(1<<(depth-level-1))
        actions.append(action)
        previous=np.repeat(previous+action,2)
    bits=np.concatenate(actions)
    packed=np.packbits(bits,bitorder='little')
    return Fraction(total,denominator),base64.b64encode(packed.tobytes()).decode(),least_mass


def solve(path,time_limit,reference=None):
    start=perf_counter()
    raw=path.read_bytes()
    instance=json.loads(raw)
    offsets,csc,rhs=matrix(instance)
    N=int(offsets[-1])
    z=np.zeros(N)
    z[0]=1.
    origin=dict(instance_id=instance['instance_id'], input_sha256=hashlib.sha256(raw).hexdigest(),
                original_binary_variables=instance['size_counts']['binary_variables'],
                original_structural_constraints=instance['size_counts']['structural_constraints'],
                bellman_free_variables=N,bellman_action_rows=2*N,bellman_matrix_nonzeros=len(csc[0]),
                precision='All conditional transition coefficients are exactly 1/2 and immediate costs are integers.',
                gurobi_version=list(gp.gurobi.version()),time_limit=time_limit,threads=1,
                solver_soft_memory_limit_GB=3,model_preparation_seconds=perf_counter()-start)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.start()
        with gp.loadModel(env=env,numvars=N,numconstrs=2*N,modelsense=GRB.MAXIMIZE,obj=z,
                          lb=np.full(N,-GRB.INFINITY),constr_csc=csc,
                          sense=np.full(2*N,b'<',dtype='S1'),rhs=rhs) as model:
            del csc,rhs,z
            model.Params.Threads=1
            model.Params.SoftMemLimit=3
            model.Params.Method=1
            model.Params.Presolve=2
            model.Params.OptimalityTol=1e-9
            model.Params.FeasibilityTol=1e-9
            model.Params.TimeLimit=time_limit
            model.optimize()
            origin.update(native_status=model.Status,native_runtime=model.Runtime,
                          native_peak_memory_GB=model.MaxMemUsed,simplex_iterations=model.IterCount,
                          loaded_rows=model.NumConstrs,loaded_variables=model.NumVars,loaded_nonzeros=model.NumNZs)
            if model.Status!=GRB.OPTIMAL:
                return dict(**origin,passed=False,wall_seconds=perf_counter()-start)
            origin.update(native_root_value=model.ObjVal,
                          native_primal_constraint_violation=model.ConstrVio,native_dual_violation=model.DualVio)
            dual=np.asarray(model.getAttr(GRB.Attr.Pi),dtype=np.float64)
            if dual.min()< -1e-9:
                raise ArithmeticError('Negative action occupation')
            value,bits,least=recover(instance,offsets,dual)
    # Only after solving and recovering an original MP witness, load the
    # independent, previously verified reference number for the comparison.
    if reference is None:
        reference=path.parent/'scaled_solution.json'
    ref=json.loads(reference.read_bytes())
    if ref['instance_sha256']!=origin['input_sha256']:
        raise ValueError('Reference fingerprint mismatch')
    exact=Fraction(ref['objective_numerator'],ref['objective_denominator'])
    reported=Fraction.from_float(origin['native_root_value'])
    if value!=exact or reported!=exact:
        raise ArithmeticError(f'Bellman native {reported}, original policy {value}, reference {exact}')
    origin.update(passed=True,exact_reference_value=str(exact),exact_recovered_policy_value=str(value),
                  observed_absolute_error='0',reference_sha256=hashlib.sha256(reference.read_bytes()).hexdigest(),
                  original_grants_b64=bits,original_grants_encoding='Heap nodes in level order, least-significant bit first. Select the column requesting exactly those approved path bits.',
                  least_positive_occupied_action_flow=least,wall_seconds=perf_counter()-start)
    return origin


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--instance',type=Path,required=True)
    cli.add_argument('--time-limit',type=float,default=180)
    cli.add_argument('--output',type=Path)
    cli.add_argument('--reference-file',type=Path,help='verified raw solution for the final equality check')
    args=cli.parse_args()
    receipt=solve(args.instance,args.time_limit,args.reference_file)
    out=args.output or Path('gurobi_crosscheck.json')
    out.write_text(json.dumps(receipt,indent=2,allow_nan=False)+'\n',encoding='utf8')
    print(receipt['instance_id'],receipt['native_status'],receipt.get('exact_recovered_policy_value'),receipt['native_runtime'],receipt['native_peak_memory_GB'],flush=True)
    raise SystemExit(0 if receipt['passed'] else 2)

import json
"""Independently check a submitted solution against a public instance."""
from pathlib import Path
from verify_solution import read_document, verify


def tree_arrays(case):
    import numpy as np
    if case['F']!=2 or case['N'] not in range(2,21) or case['fleet']!={'initial_hubs':[0,1],'pending_pickup_hub':[0,1],'pending_delivery_hub':[1,0],'capacity':[1,1]}:raise ValueError('unsupported fleet or depth')
    if case['service_line']!={'hub_positions_km':[0,1],'speed_km_per_hour':20,'transfer_delay_minutes':0} or case['clock']['interarrival_minutes']<15:raise ValueError('incoming routes have not necessarily cleared')
    tree=case['call_tree'];N=case['N'];end=1<<N;G=end;nodes=np.arange(end,dtype=np.int64)
    if tree['encoding']!='dyadic_stage_origins_two_transfer_hubs' or tree['origin_permutation_odd']%2!=1 or tree['root_dropoff_hub'] not in (0,1) or tree['total_frequency']!=4 or tree['left_or_right_frequency']!=[1,3]:raise ValueError('incorrect finite predictor')
    # Siblings have complementary transfer destinations and positive masses.
    odd=tree['origin_permutation_odd'];offset=tree['origin_offset'];seed=tree['branch_seed'];bits=((nodes*1103515245+seed)^(nodes*214013+(seed>>5)))
    left=(1+2*((bits>>15)&1)).astype(np.int8);hub=(((bits[nodes//2]>>9)&1)^(nodes&1)).astype(np.int8);hub[1]=tree['root_dropoff_hub']
    origin=np.zeros(end,dtype=np.int64)
    for level in range(N):
        w=1<<level
        origin[w:2*w]=((2*((nodes[:w]*odd+offset)%w)+1)*(G//(2*w)))
    return N,end,G,hub,origin,left


def taxi_values(case):
    import numpy as np
    N,end,G,hub,x,left=tree_arrays(case);V=np.zeros((end,2),dtype=np.int64);policy=np.zeros((end,2),dtype=np.uint8)
    # Incoming fleets are either split or both at the parent's transfer hub.
    # Both patterns are reachable at each node. Vehicle identities are recovered
    # when issuing each plan and are immaterial only to this Bellman value.
    for level in range(N-1,0,-1):
        w=1<<level;n=np.arange(w,2*w);dest=hub[n];prior=hub[n//2]
        if level==N-1:
            ride=np.abs(dest.astype(np.int64)*G-x[n]);cost=np.stack([3*(ride+x[n]),3*(ride+G-x[n])],axis=1)
            V[n,0]=cost.min(axis=1);policy[n,0]=cost.argmin(axis=1);V[n,1]=cost[np.arange(w),prior];policy[n,1]=prior
        else:
            avg=left[n,None]*V[2*n]+(4-left[n,None])*V[2*n+1]
            v0=avg[np.arange(w),dest];v1=avg[np.arange(w),1-dest]
            policy[n,0]=v1<v0;V[n,0]=np.minimum(v0,v1)
            V[n,1]=avg[np.arange(w),(prior==dest).astype(int)];policy[n,1]=prior
    first=left[1]*V[2]+(4-int(left[1]))*V[3];rd=int(hub[1]);modes=[0,int(rd!=1),0,int(rd!=0)];root_values=[int(first[m]) for m in modes]
    act=min(range(4),key=lambda j:root_values[j]);return (N,end,G,hub,x,left),V,policy,act,root_values


def _lookup_actions(case,v,end,G,hub,x):
    """Read the policy at each physical observation, preserving vehicle IDs."""
    import numpy as np
    spec=v['encoding']
    if (spec.get('call_tree')!=case['call_tree'] or spec.get('action')!=['vehicle','a','b_prime']
            or spec.get('lookup')!='lookup[dropoff_hub][0 if x<=1/2 else 1]'
            or spec.get('selector')!='zero-based action index'
            or any(k in v for k in ('vehicle','later_pickup_delivery_ranks','root_pickup_rank','root_delivery_rank'))):
        raise ValueError('Inconsistent predictor, lookup axes or multiple vehicle encodings')
    rows=v.get('policy')
    if not isinstance(rows,list) or len(rows)!=end-1:raise ValueError('Need one policy row for every observed call')
    cars=np.empty(end-1,dtype=np.uint8)
    for i,row in enumerate(rows,1):
        if not isinstance(row,dict) or row.get('node')!=i:raise ValueError(f'Missing breadth-first policy row {i}')
        table=row['lookup'];actions=row['actions'];sel=row['selector']
        if sel not in ('constant_0','dropoff_hub','int(2*x>1)') or len(actions)!=(1 if sel=='constant_0' else 2):
            raise ValueError(f'Unsupported selector at node {i}')
        if len(table)!=2 or any(len(r)!=2 for r in table):raise ValueError(f'Incomplete lookup at node {i}')
        for dest in range(2):
            for right in range(2):
                a=table[dest][right]
                idx={'constant_0':0,'dropoff_hub':dest,'int(2*x>1)':right}[sel]
                if (not isinstance(a,list) or len(a)!=3 or any(type(c) is not int for c in a)
                        or a!=actions[idx] or a[0] not in (1,2)):
                    raise ValueError(f'Conflicting selector or vehicle at node {i}')
        a=table[int(hub[i])][int(2*x[i]>G)]
        if i==1:
            if v.get('applied_action',a)!=a:raise ValueError('Root action differs from the applied action')
            ranks=tuple(a[1:])
        elif a[1:]!=[1,2]:
            raise ValueError(f'Pickup and delivery ranks violate precedence at node {i}')
        cars[i-1]=a[0]
    return cars,ranks


def verify_taxi(case,res):
    import base64,zlib
    from fractions import Fraction as Q
    import numpy as np
    if res.get('instance_id',case['instance_id'])!=case['instance_id']:raise ValueError('wrong instance')
    pars,V,_,_,root=taxi_values(case);N,end,G,hub,x,left=pars;v=res.get('variables',res)
    if isinstance(v.get('encoding'),dict):
        cars,ranks=_lookup_actions(case,v,end,G,hub,x)
    else:
        if v.get('encoding')!='breadth_first_vehicle_ids':raise ValueError('Expected vehicle IDs or a complete physical action lookup')
        if list(v['later_pickup_delivery_ranks'])!=[1,2]:raise ValueError('Pickup and delivery ranks must be [1,2] at later calls')
        cars=np.frombuffer(zlib.decompress(base64.b64decode(v['vehicle'],validate=True)),dtype=np.uint8)
        ranks=(v['root_pickup_rank'],v['root_delivery_rank'])
    if len(cars)!=end-1 or not np.all((cars==1)|(cars==2)):raise ValueError('incorrect vehicle at an observed call')
    if ranks not in ((1,2),(3,4)):raise ValueError('unit-capacity or pickup precedence violation')
    # Whole-policy simulation retains individual taxi identities, unlike the
    # Bellman bound, which uses only occupied hubs. Every internal route has
    # cleared before the following 20-minute call, even the initial four stops.
    post=np.array([1,0],dtype=np.int8)
    if ranks==(3,4):post[cars[0]-1]=hub[1]
    incoming=np.repeat(post[None,:],2,axis=0);mass=np.array([left[1],4-left[1]],dtype=np.int64)
    for level in range(1,N):
        w=1<<level;n=np.arange(w,2*w);a=cars[n-1]-1;start=incoming[np.arange(w),a]
        if level==N-1:
            cost=3*(np.abs(start.astype(np.int64)*G-x[n])+np.abs(hub[n].astype(np.int64)*G-x[n]))
            num=int(np.dot(mass,cost))
        else:
            incoming[np.arange(w),a]=hub[n];incoming=np.repeat(incoming,2,axis=0);mass=np.column_stack((mass*left[n],mass*(4-left[n]))).ravel()
    actual=Q(num,G*4**(N-1))-6;bound=Q(min(root),G*4**(N-1))-6
    if 'objective_exact' in res and Q(res['objective_exact'])!=actual:raise ValueError('physical policy expected incremental cost')
    if 'objective_value' in res and abs(float(res['objective_value'])-float(actual))>1e-8:raise ValueError('reported scalar cost')
    if actual<bound:raise ArithmeticError('Policy beats its lower bound')
    return dict(passed=True,feasibility_passed=True,optimality_passed=actual==bound,objective=float(actual),objective_exact=str(actual),bellman_lower_bound=str(bound),physical_policies_replayed=end-1)


def check(instance_path, solution_path):
    case=json.loads(Path(instance_path).read_bytes());res=json.loads(Path(solution_path).read_bytes())
    if case.get('family')=='source_binary_pickup_line':return verify_taxi(case,res)
    try:
        if not __debug__:
            raise RuntimeError("Use the checker with assertions enabled")
        instance,solution=Path(instance_path),Path(solution_path)
        data,size=read_document(instance)
        named = (isinstance(res.get('encoding'),dict) and res['encoding'].get('position')=='km'
                 and res.get('scope')=='full_history_tree')
        result,_=read_document(solution,integer_output=not named)
        checks=[]
        cost=verify(data,result,size,checks)
        if isinstance(cost,dict):return cost
        if cost is not None:
            actual,bound=cost
            return dict(passed=True,feasibility_passed=True,optimality_passed=actual==bound,
                        objective=float(actual),objective_exact=str(actual),checks=checks)
        return dict(passed=True,instance_id=data["instance_id"],checks=checks)
    except Exception as exc:
        return dict(passed=False,error=f"{type(exc).__name__}: {exc}")

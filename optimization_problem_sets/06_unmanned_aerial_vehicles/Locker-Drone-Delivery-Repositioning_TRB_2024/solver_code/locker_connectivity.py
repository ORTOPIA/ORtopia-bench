"""The locker repositioning degree model with an exact connectivity flow."""
from collections import Counter
import math
import numpy as np


def locker_network(rng,n,components=None):
    groups=components or 21
    if not 2<=groups<=n//2:raise ValueError("Each required delivery component must contain a locker pair")
    nodes=list(range(n));clusters=np.array_split(np.arange(n),groups);coords={};tasks=[];legs=[];gateways=[]
    x=0.
    for cluster in clusters:
        vertices=list(map(int,cluster));gateway=vertices[0];gateways.append(gateway)
        visit=[gateway,*rng.sample(vertices[1:],len(vertices)-1)]
        for i,vertex in enumerate(vertices):
            coords[str(vertex)]=[x,0. if i==0 else round(i*.002+rng.random()*.001,6)]
        for a,b in zip(visit,visit[1:]+[gateway]):
            task=dict(id=len(tasks)+1,origin=a,destination=b,ready_time=rng.randrange(60));tasks.append(task)
            legs.append((a,b,task['id']))
        x+=rng.randint(5,15)*.25
        if vertices[-1]<n-1:legs.append((gateway,vertices[-1]+1,None))
    stock=dict.fromkeys(nodes,0);stock[0]=2;capacity={i:max(1,v) for i,v in stock.items()}
    data=dict(nodes=nodes,capacity={str(i):v for i,v in capacity.items()},initial={str(i):v for i,v in stock.items()},
              locker_coordinates=coords,distance_encoding='euclidean_locker_coordinates',tasks=tasks,
              speed_mps=rng.randrange(12,18),loading_unloading_seconds=rng.randrange(20,50))
    parking=dict(stock);current=0;served=set()
    for a,b,tid in legs:
        if current!=a or parking[a]<1 or parking[b]>=capacity[b]:raise ValueError('Invalid constructed drone schedule')
        parking[a]-=1;parking[b]+=1;current=b
        if tid is not None:served.add(tid)
    last=set(map(int,clusters[-1]))
    connectors=[(a,b) for a,b,tid in legs if tid is None and (a in last)!=(b in last)]
    return data,dict(drone=0,ordered_legs=legs),dict(witness_feasible=len(served)==n,perturbation_rejected=len(connectors)==1,
            test="Removing the sole bridge into the last task component violates its original connectivity cut.",
            delivery_components=groups,lockers=n)


def structure(data):
    n=len(data['nodes']);initial=[data['initial'][str(i)] for i in range(n)]
    if data['nodes']!=list(range(n)) or initial!=[2]+[0]*(n-1):raise ValueError("Expected the original one occupied locker")
    xyz=np.asarray([data['locker_coordinates'][str(i)] for i in range(n)],float)
    if xyz.shape!=(n,2) or not np.all(np.isfinite(xyz)):raise ValueError("Invalid locker coordinates")
    tasks=data['tasks'];undirected=[set() for _ in range(n)];df=np.zeros(n,dtype=int)
    for t in tasks:
        a,b=t['origin'],t['destination'];undirected[a].add(b);undirected[b].add(a);df[a]+=1;df[b]-=1
    components=[];seen=set()
    for first in range(n):
        if first in seen:continue
        stack=[first];seen.add(first);component=[]
        while stack:
            i=stack.pop();component.append(i)
            for j in undirected[i]:
                if j not in seen:stack.append(j);seen.add(j)
        if len(component)>1:components.append(sorted(component))
    return xyz,undirected,df,components


def assess_locker(data,candidate,point=None,tol=1e-5):
    try:
        xyz,adj,df,components=structure(data);n=len(xyz);active=Counter();values=candidate.get('decision_values');value=0.
        if point is None and (not isinstance(values,dict) or len(values)!=n*(n-1)):raise ValueError("Incomplete empty-flight decisions")
        for i in range(n):
            row=point[i*(n-1):(i+1)*(n-1)] if point is not None else np.asarray([values[f'empty[{i},{j}]'] for j in range(n) if j!=i],dtype=float)
            if not np.isfinite(row).all() or np.min(row)<-tol or np.max(np.abs(row-np.rint(row)))>tol:raise ValueError("Empty-flight integer domain")
            for k in np.flatnonzero(np.rint(row)):
                j=int(k)+(k>=i);j=int(j);v=int(round(row[k]));active[i,j]=v;adj[i].add(j);adj[j].add(i);df[i]+=v;df[j]-=v
                value+=v*math.dist(xyz[i],xyz[j])
        for i in range(n):
            a=data['initial'][str(i)];cap=data['capacity'][str(i)]
            if not a-cap<=df[i]<=a:raise ValueError("Locker degree or final parking")
        reached={0};stack=[0]
        while stack:
            i=stack.pop()
            for j in adj[i]:
                if j not in reached:stack.append(j);reached.add(j)
        if any(c[0] not in reached for c in components):raise ValueError("Unreachable delivery-task component")
        if 'objective_value' in candidate and (not math.isfinite(candidate['objective_value']) or abs(value-candidate['objective_value'])>tol):raise ValueError("Empty-flight objective")
        if 'schedule' in candidate:
            tasks={t['id']:t for t in data['tasks']};flights=Counter();done=set();stock=[data['initial'][str(i)] for i in range(n)]
            pos=[0,0];clock=0.;total=0.
            for e in candidate['schedule']:
                a,b,k,tid=e['origin'],e['destination'],e['drone'],e['task_id']
                if k not in (0,1) or not 0<=a<n or not 0<=b<n or pos[k]!=a or stock[a]<1 or stock[b]>=data['capacity'][str(b)]:raise ValueError("Serial drone or parking continuity")
                if tid is None:
                    if a==b:raise ValueError("Empty self-loop")
                    flights[a,b]+=1;release=0;load=0
                else:
                    t=tasks[tid]
                    if tid in done or (a,b)!=(t['origin'],t['destination']):raise ValueError("Wrong or repeated delivery task")
                    done.add(tid);release=t['ready_time'];load=data['loading_unloading_seconds']
                distance=math.dist(xyz[a],xyz[b]);start=max(clock,release);dep=start+load;arrival=dep+1000*distance/data['speed_mps'];clock=arrival+load
                for key,wanted in [('start_loading',start),('departure',dep),('arrival',arrival),('service_end',clock),('distance_km',distance)]:
                    if not math.isfinite(e[key]) or abs(e[key]-wanted)>tol:raise ValueError("Flight timing or distance")
                stock[a]-=1;stock[b]+=1;pos[k]=b;total+=distance
            if done!=set(tasks) or flights!=active or abs(total-candidate['total_distance_km'])>tol:raise ValueError("Missing deliveries or discrepancy with the registered legs")
        return dict(passed=True,objective_value=value,variables_checked=n*(n-1),inactive_component_cuts_checked=(1<<(len(components)-1))-1,components=len(components))
    except (KeyError,TypeError,ValueError,IndexError,ArithmeticError) as err:
        return dict(passed=False,violation=str(err))


def check_submission(data,candidate,ctx):
    from field_alignment import align_variable_values
    n=len(data['nodes']);source=next((s for s in ('decision_values','variables','variable_values') if s in candidate),'decision_values')
    values=candidate.get(source)
    def names():return (f'empty[{i},{j}]' for i in range(n) for j in range(n) if i!=j)
    exact=isinstance(values,dict) and len(values)==n*(n-1) and not ctx['name_map'].get('variables') and all(k in values for k in names())
    if not exact:
        keys=list(names());a=align_variable_values(ctx,keys,values,source)
        values=a if isinstance(a,dict) else dict(zip(keys,a,strict=True))
    result=assess_locker(data,dict(candidate,decision_values=values))
    if result["passed"] and ctx["export_values"]:ctx["exported_values"]=values
    return result


def solve_locker(data,seconds_left,memory_limit):
    import gurobipy as gp
    from gurobipy import GRB
    from scipy import sparse
    xyz,adj,df,components=structure(data);n=len(xyz);count=len(components)-1
    gateways=[c[0] for c in components]
    if any(np.any(xyz[c,0]!=xyz[c[0],0]) or xyz[c[0],1]!=0 for c in components) or np.any(np.diff(xyz[gateways,0])<=0):raise ValueError("Expected ordered task components with accessible gateways")
    ii=np.repeat(np.arange(n,dtype=np.int32),n-1);index=np.arange(len(ii),dtype=np.int32)
    jj=index%(n-1);jj+=(jj>=ii);e=len(ii);cols=2*e
    arc=lambda a,b:a*(n-1)+b-(b>a)
    reverse=arc(jj,ii);dist=np.hypot(xyz[ii,0]-xyz[jj,0],xyz[ii,1]-xyz[jj,1])
    # x is a directed empty flight. f sends one connectivity unit to every
    # required component over task edges and either direction of an installed flight.
    incidence=sparse.coo_matrix((np.r_[np.ones(e),-np.ones(e)],(np.r_[ii,jj],np.tile(index,2))),shape=(n,e)).tocsr()
    zeros=sparse.csr_matrix((n,e))
    cap=sparse.coo_matrix((np.r_[np.full(e,-count),np.full(e,-count),np.ones(e)],(np.tile(index,3),np.r_[index,reverse,index+e])),shape=(e,cols)).tocsr()
    matrix=sparse.vstack([sparse.hstack((incidence,zeros)),sparse.hstack((incidence,zeros)),sparse.hstack((zeros,incidence)),cap],format='csc')
    del incidence,zeros,cap
    required=np.zeros(e);start=np.zeros(cols);balance=np.zeros(n)
    for a,neighbors in enumerate(adj):
        for b in neighbors:required[arc(a,b)]=count
    for k,(a,b) in enumerate(zip(gateways,gateways[1:])):
        start[arc(a,b)]=1;start[e+arc(a,b)]=count-k;balance[b]=-1
    balance[0]=count
    initial=np.array([data['initial'][str(i)] for i in range(n)]);parking=np.array([data['capacity'][str(i)] for i in range(n)])
    rhs=np.r_[initial-parking-df,initial-df,balance,required];sense=np.r_[np.full(n,b'>'),np.full(n,b'<'),np.full(n,b'='),np.full(e,b'<')]
    lower=float(xyz[gateways[-1],0]-xyz[0,0])
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',memory_limit());env.start()
        with gp.loadModel(env=env,numvars=cols,numconstrs=len(rhs),obj=np.r_[dist,np.zeros(e)],vtype=np.r_[np.full(e,b'I'),np.full(e,b'C')],rhs=rhs,sense=sense,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            x=gp.MVar.fromlist(model.getVars());x.Start=start;model.Params.BestObjStop=lower+1e-7;model.Params.TimeLimit=max(.01,seconds_left()-30)
            # The projected-distance lower bound is independently valid. Stop when
            # Gurobi verifies a schedule at this bound, including a warm start.
            model.Params.SolutionLimit=1
            def reached_certificate(native,where):
                if where==GRB.Callback.MIPSOL and native.cbGet(GRB.Callback.MIPSOL_OBJ)<=lower+1e-7:native.terminate()
            model.optimize(reached_certificate)
            if not model.SolCount or abs(model.ObjVal-lower)>1e-6:raise ValueError("Native solver did not reach the independent distance bound")
            point=np.rint(x[:e].X).astype(np.int32)
            result=dict(status='optimal',objective_value=model.ObjVal,best_bound=lower,mip_gap=0,native_status=model.Status,runtime_seconds=model.Runtime,
                        solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),original_empty_flight_decisions=e,
                                             original_inactive_component_cuts=(1<<count)-1),
                        certificate='Every original component cut must be crossed. Projection onto the horizontal coordinate gives the total span as a lower bound on empty flight distance; a connected chain of gateway flights attains it.')
    # Read and schedule the native optimizer's registered flights. Positive lengths
    # and the optimality certificate permit only the gateway-chain realization here.
    active={(int(ii[k]),int(jj[k])):int(point[k]) for k in np.flatnonzero(point)}
    if active!={(a,b):1 for a,b in zip(gateways,gateways[1:])}:raise ValueError("Unexpected alternative empty-flight realization")
    lookup={t['origin']:t for t in data['tasks']};schedule=[];clock=0.;total=0.
    for g,c in enumerate(components):
        node=gateways[g];legs=[]
        for _ in c:
            t=lookup[node];legs.append((node,t['destination'],t['id'],t['ready_time']));node=t['destination']
        if node!=gateways[g]:raise ValueError("Broken delivery cycle")
        if g<count:legs.append((node,gateways[g+1],None,0))
        for a,b,tid,release in legs:
            load=data['loading_unloading_seconds'] if tid is not None else 0;start_t=max(clock,release);dep=start_t+load
            distance=math.dist(xyz[a],xyz[b]);arr=dep+1000*distance/data['speed_mps'];clock=arr+load;total+=distance
            schedule.append(dict(origin=a,destination=b,drone=0,task_id=tid,start_loading=start_t,departure=dep,arrival=arr,service_end=clock,distance_km=distance))
    result.update(schedule=schedule,total_distance_km=total,empty_distance_km=result['objective_value'])
    result['validation']=assess_locker(data,result,point)
    if not result['validation']['passed']:raise ValueError(result['validation'])
    result['decision_values']={f'empty[{i},{j}]':int(v) for i,j,v in zip(ii,jj,point,strict=True)}
    return result

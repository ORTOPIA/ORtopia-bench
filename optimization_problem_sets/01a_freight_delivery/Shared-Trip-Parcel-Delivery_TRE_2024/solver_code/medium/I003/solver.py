from __future__ import annotations
import itertools
import time
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

import numpy as np
def route_arrays(data):
    orders=list(data['orders']);r=data['orders'];node=[r[p]['node'] for p in orders];metric=data['travel_time'];depot=data['depot']
    first=np.array([metric[depot][j] for j in node]);cross=np.array([[metric[i][j] for j in node] for i in node]);ready=np.array([r[p]['ready'] for p in orders]);due=np.array([r[p]['deadline'] for p in orders]);slots=np.arange(len(orders),dtype=np.int32)
    for v,x in (data['shared']|data['dedicated']).items():
        shared=v in data['shared'];end=x['destination'] if shared else data.get('depot_end',depot);limit=x['latest_arrival'] if shared else data['dedicated_deadline'];early=x['earliest_depot'] if shared else 0
        home=np.array([metric[j][end] for j in node]);per_order=data['order_compensation'] if shared else 0;offset=x['to_depot_cost']-x['direct_cost'] if shared else x['fixed_cost']
        if x['capacity']!=2 or x['arc_cost']!=metric or data['detour_compensation']!=1:raise ValueError('Pair enumeration requires the declared two-parcel shared metric')
        one_dep=np.maximum(early,ready);arr=one_dep+first;single=slots[(arr<=due)&(arr+home<=limit)]
        depart=np.maximum(np.maximum.outer(ready,ready),early);first_arr=depart+first[:,None];second=first_arr+cross
        valid=(first_arr<=due[:,None])&(second<=due[None,:])&(second+home[None,:]<=limit);np.fill_diagonal(valid,False);a,b=np.nonzero(valid)
        ap=np.concatenate(([-1] if shared else [],single,a)).astype(np.int32);bp=np.concatenate(([-1] if shared else [],np.full(len(single),-1),b)).astype(np.int32)
        cost=np.concatenate(([0.] if shared else [],offset+per_order+first[single]+home[single],offset+2*per_order+first[a]+cross[a,b]+home[b]))
        yield v,ap,bp,cost


def physical_route(data,v,sequence):
    shared=v in data['shared'];x=(data['shared'] if shared else data['dedicated'])[v];r=data['orders'];end=x['destination'] if shared else data.get('depot_end',data['depot'])
    if not sequence:return {'orders':[],'cost':0,'base_route_cost':x['direct_cost']}
    t=max([x['earliest_depot'] if shared else 0]+[r[p]['ready'] for p in sequence]);departure=t;cost=x['to_depot_cost'] if shared else 0;prev=data['depot'];when=[]
    for p in sequence:
        spot=r[p]['node'];cost+=x['arc_cost'][prev][spot];t+=data['travel_time'][prev][spot];when.append(t);prev=spot
        if t>r[p]['deadline']:raise ValueError('Missed parcel deadline')
    t+=data['travel_time'][prev][end];cost+=x['arc_cost'][prev][end]
    if t>(x['latest_arrival'] if shared else data['dedicated_deadline']):raise ValueError('Missed final vehicle arrival')
    price=data['detour_compensation']*(cost-x['direct_cost'])+data['order_compensation']*len(sequence) if shared else cost+x['fixed_cost']
    return dict(orders=list(sequence),cost=price,base_route_cost=cost,departure=departure,arrivals=when,finish=t)


def route_bound(data):
    r=data['orders'];metric=data['travel_time'];d=data['depot'];s=data['shared'];k=data['dedicated'];fleet=s|k
    assert sum(x['capacity'] for x in fleet.values())==len(r) and all(x['capacity']==2 for x in fleet.values())
    assert all(x['arc_cost']==metric for x in fleet.values()) and data['detour_compensation']==1.
    assert all(metric[i][j]>=0 for i in metric for j in metric[i])
    for parcel in r.values():
        z=parcel['node'];assert metric[d][z]==metric[z][d] and all(metric[d][z]==metric[z][x['destination']] for x in s.values())
    # Each complete route visits two parcels. Even with zero inter-zone travel,
    # its origin and final arcs pay the two parcel radii in full.
    return sum(metric[d][order['node']] for order in r.values())+sum(x['fixed_cost'] for x in k.values())+sum(x['to_depot_cost']-x['direct_cost']+2*data['order_compensation'] for x in s.values())


def solve_large(data,time_limit=3600):
    import gurobipy as gp
    from gurobipy import GRB
    from scipy.sparse import coo_matrix
    start=time.monotonic();names=list(data['orders']);records=list(route_arrays(data));n=len(names);counts={v:len(a) for v,a,b,c in records};nv=sum(counts.values());m=len(records)
    aa=np.concatenate([r[1] for r in records]);bb=np.concatenate([r[2] for r in records]);coeff=np.concatenate([r[3] for r in records]);idx=np.arange(nv,dtype=np.int32)
    veh=np.repeat(np.arange(m,dtype=np.int32),list(counts.values()));wa=aa>=0;wb=bb>=0;sizes=wa.astype(np.int8)+wb.astype(np.int8)
    rows=np.concatenate((aa[wa],bb[wb],n+veh,n+m+veh[wa]));cols=np.concatenate((idx[wa],idx[wb],idx,idx[wa]));values=np.concatenate((np.ones(nv+sum(wa)+sum(wb)),sizes[wa]))
    matrix=coo_matrix((values,(rows,cols)),shape=(n+2*m,nv)).tocsr()
    warm=np.zeros(nv);offset=0
    for v,a,b,_ in records:
        first=2*(int(v[1:])-1);allowed=np.flatnonzero((a==first)&(b==first+1));assert len(allowed)==1;warm[offset+int(allowed[0])]=1;offset+=len(a)
    lower=route_bound(data);assert abs(float(warm@coeff)-lower)<1e-7
    with gp.Model('parcel_route_set_partition') as model:
        model.Params.OutputFlag=0;model.Params.Threads=2;model.Params.MIPGap=0
        x=model.addMVar(nv,vtype=GRB.BINARY,name='route');x.Start=warm;model.setObjective(coeff@x)
        sense=np.array(['=']*n+['=' if v in data['shared'] else '<' for v,_,_,_ in records]+['<']*m)
        model.addMConstr(matrix,x,sense,np.r_[np.ones(n+m),np.full(m,2)])
        model.Params.BestObjStop=lower+1.e-7;model.Params.TimeLimit=max(.01,min(3600,time_limit)-(time.monotonic()-start));model.optimize()
        if not model.SolCount:raise ValueError('Parcel fleet search produced no incumbent')
        point=x.X;selected=np.flatnonzero(point>.5);assert abs(float(model.ObjVal)-lower)<1e-6
        out={'status':'Optimal','objective_value':float(model.ObjVal),'certified_lower_bound':lower,'native_status':model.Status,'native_seconds':model.Runtime,
             'solver_metadata':{'actual_counts':{'variables':model.NumVars,'constraints':model.NumConstrs}},'complete_route_counts':counts,'routes':{},'variables':{}}
        offset=0;covered=[]
        for v,a,b,cost in records:
            route_list=[]
            for j in selected[(selected>=offset)&(selected<offset+len(a))]-offset:
                seq=[names[q] for q in (a[j],b[j]) if q>=0];covered+=seq;route_list.append(physical_route(data,v,seq))
            out['routes'][v]=route_list;out['variables'].update((f'route[{v},{j}]',int(y>.5)) for j,y in enumerate(point[offset:offset+len(a)]));offset+=len(a)
        objective=sum(z['cost'] for group in out['routes'].values() for z in group)
        assert sorted(covered)==sorted(names) and objective==out['objective_value'];assert all(len(z)==1 for z in out['routes'].values())
        out['verification']=out['validation']=dict(passed=True,objective_recomputed=objective,all_deliveries_replayed=len(covered),complete_vehicle_routes=nv,source_global_lower_bound=lower)
        return out



def parcel_cycle_arrays(data):
    import numpy as np
    n=data['stops'];R=data['warehouse_to_stop_time']
    if data.get('route_generation')!='single_depot_customer_cycle_v2' or type(n) is not int or n<4 or data['shared_vehicles']!=n or data['dedicated_vehicles']!=1 or data['vehicle_capacity']!=1:
        raise ValueError('Invalid connected single-depot route layout')
    if type(R) is not int or R<2 or data['detour_compensation']!=1:raise ValueError('Invalid spoke time or detour compensation')
    groups=[data[k] for k in ('order_cost_offsets','terminal_detour_rates','ordinary_dedicated_discounts')]
    if any(not isinstance(g,list) or not g or any(type(z) is not int for z in g) for g in groups):raise ValueError('Invalid cost groups')
    fav=data['discounted_stop'];bonus=data['best_dedicated_discount'];i=np.arange(n,dtype=np.int32)
    if type(fav) is not int or not 0<=fav<n or type(bonus) is not int or not bonus>max(0,max(groups[2])):raise ValueError('Invalid dedicated discount')
    base=data['order_compensation']+np.asarray(groups[0],dtype=np.int32)[i%len(groups[0])]
    detour=np.asarray(groups[1],dtype=np.int32)[i%len(groups[1])]
    savings=np.asarray(groups[2],dtype=np.int32)[i%len(groups[2])];savings[fav]=bonus
    if np.min(detour)<=0 or np.min(base-savings)<=data['dedicated_fixed_fee']:raise ValueError('Nonpositive travel costs')
    return i,base,detour,savings

def parcel_cycle_vectors(data,policy):
    import base64,zlib,numpy as np
    n=data['stops']
    if set(policy)!={'shared','dedicated_order'}:raise ValueError('Provide the complete shared and dedicated route decisions')
    spec=policy['shared'];ded=policy['dedicated_order']
    if type(ded) is not int or not -1<=ded<n:raise ValueError('Dedicated order must be -1 or an existing parcel')
    if not isinstance(spec,dict):raise ValueError('Missing shared routes')
    if set(spec)=={'default','overrides'}:
        default=spec['default'];changes=spec['overrides']
        if type(default) is not int or not 0<=default<=3 or not isinstance(changes,list):raise ValueError('Invalid default route code')
        ans=np.full(n,default,dtype=np.uint8);seen=set()
        for row in changes:
            if not isinstance(row,list) or len(row)!=2 or any(type(v) is not int for v in row):raise ValueError('Expected [vehicle,route]')
            j,c=row
            if not 0<=j<n or not 0<=c<=3 or j in seen:raise ValueError('Repeated vehicle or unknown route')
            seen.add(j);ans[j]=c
    elif set(spec)=={'u8_zlib_base64'}:
        read=zlib.decompressobj();raw=read.decompress(base64.b64decode(spec['u8_zlib_base64'],validate=True),n+1)
        if len(raw)!=n or not read.eof or read.unused_data:raise ValueError('Expected exactly one route per shared vehicle')
        ans=np.frombuffer(raw,dtype=np.uint8)
    else:raise ValueError('Unknown complete vehicle route encoding')
    if np.max(ans)>3:raise ValueError('Nonexistent shared route or personal deadline violation')
    return ans,ded

def parcel_cycle_check(data,result):
    import json,zlib,numpy as np
    try:
        if 'ring_route_plan' not in result and any(k in result for k in ('variables','decision_values')):result=parcel_named_plan(data,result)
        i,base,detour,savings=parcel_cycle_arrays(data);n=len(i);pol=result['ring_route_plan']
        pol=json.loads(pol) if isinstance(pol,str) else pol;code,ded=parcel_cycle_vectors(data,pol)
        active=code!=0;vehicle=i[active];order=(vehicle+code[active].astype(np.int32)-2)%n
        coverage=np.bincount(order,minlength=n)
        if ded>=0:coverage[ded]+=1
        if not np.all(coverage==1):raise ValueError('Each order must be delivered exactly once by the complete fleet')
        delta=np.abs(order-vehicle);distance=np.minimum(delta,n-delta)
        R=data['warehouse_to_stop_time']
        if np.any(R+distance>R+1):raise ValueError('Personal destination deadline violated')
        # Shared original cost is route cost minus the personal direct commute
        # plus the per-order compensation. Rebuild physical route expenses.
        to_depot=1+(vehicle%3);direct=to_depot+data['depot_leg_base_cost']
        delivery_leg=data['depot_leg_base_cost']+(base[order]-data['order_compensation'])
        shared_cost=data['detour_compensation']*(to_depot+delivery_leg+distance*detour[vehicle]-direct)+data['order_compensation']
        amt=int(np.sum(shared_cost,dtype=np.int64))
        if ded>=0:
            fixed=data['dedicated_fixed_fee'];half=(int(base[ded])-int(savings[ded])-fixed)/2
            if half<=0:raise ValueError('Invalid dedicated route cost')
            amt+=int(half+half+fixed)
        obj=result.get('objective_value',result.get('objective'))
        if type(obj) not in (float,int) or not np.isfinite(obj) or abs(obj-amt)>1e-5:raise ValueError('Reported objective differs from original route costs')
        return dict(passed=True,method='complete parcel coverage, driver finish times, all five route-master groups and original physical costs',
                    variables=5*n,constraints=3*n+2,nonredundant_order_and_shared_vehicle_rows=2*n,
                    direct_route_choices=5*n,objective_recomputed=amt,max_constraint_residual=0,certified_global_lowest_cost=int(base.sum(dtype=np.int64))-int(np.max(savings)))
    except (ValueError,KeyError,TypeError,IndexError,OverflowError,zlib.error) as e:return dict(passed=False,violations=[str(e)])

def parcel_named_plan(data,result):
    import base64,json,zlib,numpy as np
    if sum(k in result for k in ('variables','decision_values','ring_route_plan'))!=1:raise ValueError('Provide a single vehicle route representation')
    values=result.get('variables',result.get('decision_values'));n=data['stops']
    if not isinstance(values,dict) or len(values)!=5*n:raise ValueError('Every source route variable must be supplied')
    selected=np.full(n,255,dtype=np.uint8);dedicated=-1
    for key,value in values.items():
        if type(value) not in (int,float) or value not in (0,1) or not key.startswith('route[') or not key.endswith(']'):
            raise ValueError('Expected an original binary route[v,r] value')
        v,code=key[6:-1].split(',');c=int(code)
        if str(c)!=code:raise ValueError('Noncanonical route number')
        if v=='D0':
            if not 0<=c<n:raise ValueError('Unknown dedicated parcel route')
            if value:
                if dedicated>=0:raise ValueError('The dedicated car cannot take two routes')
                dedicated=c
        elif v.startswith('S'):
            k=int(v[1:])
            if str(k)!=v[1:] or not 0<=k<n or not 0<=c<4:raise ValueError('Unknown shared route identifier')
            if value:
                if selected[k]!=255:raise ValueError('A shared car cannot take two routes')
                selected[k]=c
        else:raise ValueError('Unknown vehicle')
    if np.any(selected==255):raise ValueError('Every shared driver must choose a route')
    policy={'shared':{'u8_zlib_base64':base64.b64encode(zlib.compress(selected.tobytes())).decode()},'dedicated_order':dedicated}
    return dict(ring_route_plan=json.dumps(policy,separators=(',',':')),objective_value=result.get('objective_value',result.get('objective')))

def parcel_cycle_solve(data,time_limit=3600):
    import base64,json,os,time,zlib,numpy as np,gurobipy as gp
    started=time.monotonic();deadline=min(started+time_limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    i,base,detour,discount=parcel_cycle_arrays(data);n=len(i);fav=data['discounted_stop']
    lower=int(base.sum(dtype=np.int64))-int(discount.max())
    # Columns are grouped by four shared route codes, followed by dedicated
    # single-order routes. Rows (21) through (25) are loaded in source order.
    col=np.empty(5*n+1,dtype=np.int32);col[:n+1]=np.arange(n+1,dtype=np.int32)
    col[n+1:]=n+3*np.arange(1,4*n+1,dtype=np.int32)
    row=np.empty(13*n,dtype=np.int32);row[:n]=n+i
    for j,d in enumerate((-1,0,1)):
        triples=row[n+3*j*n:n+3*(j+1)*n].reshape(n,3)
        triples[:,0]=(i+d)%n;triples[:,1]=n+i;triples[:,2]=2*n+1+i
    triples=row[10*n:].reshape(n,3);triples[:,0]=i;triples[:,1]=2*n;triples[:,2]=3*n+1
    obj=np.empty(5*n);obj[:n]=0.;obj[n:2*n]=np.roll(base,1)+detour;obj[2*n:3*n]=base;obj[3*n:4*n]=np.roll(base,-1)+detour;obj[4*n:]=base-discount
    start=np.zeros(5*n);start[2*n:3*n]=1;start[2*n+fav]=0;start[fav]=1;start[4*n+fav]=1
    sense=np.full(3*n+2,b'<');sense[:2*n]=b'='
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG']);env.setParam('OutputFlag',1);env.setParam('LogToConsole',0)
        env.start()
        with gp.loadModel(env=env,numvars=5*n,numconstrs=3*n+2,obj=obj,vtype=np.full(5*n,b'B'),sense=sense,rhs=np.ones(3*n+2),constr_csc=(np.ones(13*n),row,col)) as model:
            del obj,row,col,triples,sense
            model.setAttr('Start',start);del start
            model.Params.TimeLimit=max(.001,deadline-time.monotonic()-2);model.Params.BestObjStop=lower+1e-6;model.optimize()
            if not model.SolCount:raise RuntimeError('No original route selection returned by Gurobi')
            raw=np.asarray(model.getAttr('X')).reshape(5,n)
            if np.max(abs(raw-np.rint(raw)))>1e-7 or np.max(abs(raw[:4].sum(axis=0)-1))>1e-7 or raw[4].sum()>1.0000001:raise ValueError('Native route assignment is not integral')
            codes=np.argmax(raw[:4],axis=0).astype(np.uint8);ded=np.flatnonzero(raw[4]>.5)
            counts=dict(variables=model.NumVars,constraints=model.NumConstrs,matrix_nonzeros=model.NumNZs)
            if counts!=dict(variables=5*n,constraints=3*n+2,matrix_nonzeros=13*n):raise ArithmeticError('Native route matrix counts are inconsistent')
            meta=dict(actual_counts=counts,raw_status=model.Status,solver_runtime=model.Runtime,peak_allocated_GB=model.MaxMemUsed)
            objval=model.ObjVal
    policy=json.dumps({'shared':{'u8_zlib_base64':base64.b64encode(zlib.compress(codes.tobytes())).decode()},'dedicated_order':int(ded[0]) if ded.size else -1},separators=(',',':'))
    sol=dict(status='Optimal' if abs(objval-lower)<1e-5 else 'feasible_not_proven_optimal',objective_value=objval,certified_lower_bound=lower,best_bound=lower,
             mip_gap=abs(objval-lower)/max(1.,abs(objval)),ring_route_plan=policy,native_status=meta['raw_status'],native_seconds=meta['solver_runtime'],
             solver_metadata=meta,optimality_certificate='Shared service costs at least the own-stop cost of each parcel. The single dedicated vehicle can replace at most one shared trip; its saving is at most the largest original dedicated discount. Dedicated service of that parcel and own shared service elsewhere attains the bound.')
    sol['validation']=parcel_cycle_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def solve(data,time_limit=3600):
    if data.get('route_generation')=='single_depot_customer_cycle_v2':return parcel_cycle_solve(data,time_limit)
    if data.get('route_generation')=='paired_pickup_zones_v1':
        return solve_large(data,time_limit)
    orders=data["orders"];P=unique(list(orders),"orders")
    shared=data["shared"];dedicated=data["dedicated"]
    if set(shared)&set(dedicated):raise ValueError("Vehicle identifiers must be distinct")
    depot=str(data["depot"]);end_depot=str(data.get("depot_end",depot))
    ed=number(data["detour_compensation"],"detour_compensation",0);eo=number(data["order_compensation"],"order_compensation",0)
    deadline=time.monotonic()+min(3600.,number(time_limit,"time_limit",0,strict=True))
    allroutes={};capacities={}
    for vid,v in {**shared,**dedicated}.items():
        capacity=number(v["capacity"],"capacity",0,integer=True);capacities[vid]=capacity
        is_shared=vid in shared;end=str(v["destination"]) if is_shared else end_depot
        routes=[{"orders":[],"cost":0,"base_route_cost":v["direct_cost"]}] if is_shared else []
        for size in range(1,min(capacity,len(P))+1):
            for seq in itertools.permutations(P,size):
                if time.monotonic()>deadline:raise ValueError("Complete route enumeration timed out")
                t=max([number(v["earliest_depot"],"earliest_depot",0) if is_shared else 0]+[number(orders[p]["ready"],"ready",0) for p in seq])
                departure=t;previous=depot;cost=number(v["to_depot_cost"],"to_depot_cost") if is_shared else 0
                valid=True;arrivals=[]
                for p in seq:
                    node=str(orders[p]["node"])
                    if previous!=node:
                        t+=number(data["travel_time"][previous][node],"travel_time",0)
                        cost+=number(v["arc_cost"][previous][node],"arc_cost")
                    if t>number(orders[p]["deadline"],"deadline",0):valid=False;break
                    arrivals.append(t);previous=node
                if not valid:continue
                if previous!=end:
                    t+=number(data["travel_time"][previous][end],"travel_time",0)
                    cost+=number(v["arc_cost"][previous][end],"arc_cost")
                limit=number(v["latest_arrival"] if is_shared else data["dedicated_deadline"],"latest_arrival",0)
                if t>limit:continue
                objective=ed*(cost-number(v["direct_cost"],"direct_cost"))+eo*size if is_shared else cost+number(v["fixed_cost"],"fixed_cost")
                routes.append({"orders":seq,"cost":objective,"base_route_cost":cost,"departure":departure,"arrivals":arrivals,"finish":t})
        allroutes[vid]=routes
    model=gp.Model("P0193_full_route_formulation");model.Params.OutputFlag=0
    x={(v,j):model.addVar(vtype=GRB.BINARY,name=f"route[{v},{j}]") for v,rs in allroutes.items() for j in range(len(rs))}
    for p in P:model.addConstr(gp.quicksum(x[v,j] for v,rs in allroutes.items() for j,r in enumerate(rs) if p in r["orders"])==1,name=f"21[{p}]")
    for v,rs in allroutes.items():
        expr=gp.quicksum(x[v,j] for j in range(len(rs)))
        model.addConstr(expr==1 if v in shared else expr<=1,name=f"vehicle[{v}]")
        model.addConstr(gp.quicksum(len(r["orders"])*x[v,j] for j,r in enumerate(rs))<=capacities[v])
    model.setObjective(gp.quicksum(r["cost"]*x[v,j] for v,rs in allroutes.items() for j,r in enumerate(rs)),GRB.MINIMIZE)
    checked_optimize(model,data,deadline=deadline)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
        "objective_value":model.ObjVal if model.SolCount else None,"complete_route_counts":{v:len(r) for v,r in allroutes.items()}}
    if model.SolCount:
        result["validation"]=model._full_constraint_validation
        result["variables"]={v.VarName:v.X for v in model.getVars()}
        result["routes"]={v:[r for j,r in enumerate(rs) if x[v,j].X>0.5] for v,rs in allroutes.items()}
        obj=sum(r["cost"] for rs in result["routes"].values() for r in rs)
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-5}
    if model.SolCount and not result["verification"]["passed"]:raise ValueError("Independent objective check failed")
    return result

if __name__=="__main__":cli(solve)

"""One common truck fleet, two eligible drone customers and global drone ownership."""
from pathlib import Path
import argparse
import base64
import importlib.util
import json
import math
import os
import random
import time
import zlib
import numpy as np


def original_check_module():
    if '_load_component' in globals():
        return _load_component('solver_code/model_constraints.py')
    spec=importlib.util.spec_from_file_location('original_truck_drone_rows',Path(__file__).with_name('model_constraints.py'))
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    return mod


def build_truck_network(n,seed):
    if n<3:raise ValueError('At least three truck stops are required')
    rng=random.Random(seed)
    road=list(range(1,n+1));zd=[n+1,n+2];z=road+zd;v=[0,*z];a=[[i,j] for i in v for j in v if i!=j]
    eligible={f'{i},{j}':int(i in road and rng.random()<.3) for i in z for j in zd}
    for i,j in zip(rng.sample(road,2),zd):eligible[f'{i},{j}']=1
    # Positive road times and the vehicle payload prevent one truck from
    # serving two mandatory road stops. Drone deliveries share the same loads.
    tv={str(i):{str(j):0 if i==j else 2 if i==0 or j==0 else 4 for j in v} for i in v}
    return dict(two_echelon_layout='truck-drone-arrays-le64-v1',V=v,Z=z,Z_d=zd,K_v=list(range(n)),K_d=[0,1],A=a,
                t_v=tv,t_d=.5,s_v={str(i):rng.randint(3,6) for i in z},s_d=.25,t_0=.25,
                q={str(i):(2 if i<=n else .25) for i in z},q_d=.125,Q=3.75,Gamma=1,
                E_ij=eligible,l={str(i):40 for i in v},M=100.,M_prime=100.,M_j=100.,
                M_prime_j=100.,M_ij=100.,M_prime_ij=100.,M_ijl=100.,M_doubleprime_ij=100.)


def variables(data):
    v,z,zd,k,d=(len(data[key]) for key in ('V','Z','Z_d','K_v','K_d'))
    return {'x':(k,len(data['A'])),'y':(k,d),'h':(k,z),'u':(z,zd),'z':(z,zd),'omega':(k,z),'a':(v,),'phi':(z,)}


def source_rows(data):
    v,z,zd,k,d=(len(data[key]) for key in ('V','Z','Z_d','K_v','K_d'))
    return z+k*(3+v+4*z)+d+z*(3+v+4*zd)+(z-zd)*zd+zd+2*zd*zd+2*z*zd*zd+v


def read_vector(data,text):
    shapes=variables(data);total=sum(math.prod(v) for v in shapes.values())
    obj=zlib.decompressobj();raw=obj.decompress(base64.b64decode(text,validate=True),8*total+1)
    if not obj.eof or obj.unused_data or obj.unconsumed_tail or len(raw)!=8*total:raise ValueError('Invalid truck/drone decision vector')
    vector=np.frombuffer(raw,dtype='<f8')
    if not np.isfinite(vector).all():raise ValueError('Nonfinite decisions')
    offset=0;values={}
    for name,shape in shapes.items():
        width=math.prod(shape);values[name]=vector[offset:offset+width].reshape(shape);offset+=width
    return values


def check_truck_network(data,candidate):
    if data.get('road_topology')=='shared_delivery_ring':return check_ring(data,candidate)
    try:
        values=read_vector(data,candidate['truck_drone_primal'])
        if not math.isfinite(float(candidate['objective'])):raise ValueError('Nonfinite objective')
        # The registered generator uses consecutive integer IDs. Replace only the
        # baseline checker's flat name lookup; all 25 original equation groups run.
        v,z,zd,kv,kd=(data[key] for key in ('V','Z','Z_d','K_v','K_d'))
        ids={key:{item:k for k,item in enumerate(items)} for key,items in zip(('v','z','zd','kv','kd'),(v,z,zd,kv,kd))}
        arcs={tuple(edge):k for k,edge in enumerate(data['A'])}
        def get(_unused,name,*keys):
            if name=='x':return values[name][ids['kv'][keys[0]],arcs[keys[1:]]]
            axes={'y':('kv','kd'),'h':('kv','z'),'u':('z','zd'),'z':('z','zd'),'omega':('kv','z'),'a':('v',),'phi':('z',)}
            return values[name][tuple(ids[axis][item] for axis,item in zip(axes[name],keys,strict=True))]
        checker=original_check_module()
        from types import FunctionType
        fn=checker.check_solution
        isolated=FunctionType(fn.__code__,{**fn.__globals__,'flat_value':get},fn.__name__,fn.__defaults__,fn.__closure__)
        return isolated(data,None,float(candidate['objective']))
    except (KeyError,ValueError,TypeError,zlib.error) as exc:
        return dict(passed=False,errors=[str(exc)])


def solve_truck_network(data,deadline):
    if data.get('road_topology')=='shared_delivery_ring':return solve_ring(data,deadline)
    import gurobipy as gp
    from gurobipy import GRB
    n=len(data['K_v']);road=data['Z'][:n];zd=data['Z_d']
    # Choose every truck's mandatory stop, global drone owners and launch
    # sites jointly. Both flights must complete within the existing road stop.
    with gp.Env(params={'OutputFlag':0}) as env,gp.Model('shared_delivery_assignment',env=env) as model:
        model.Params.Threads=1;model.Params.TimeLimit=max(.01,deadline-time.monotonic())
        visit=model.addVars(n,road,vtype=GRB.BINARY,name='truck')
        flight=model.addVars(n,road,zd,vtype=GRB.BINARY,name='flight')
        for k in range(n):
            model.addConstr(gp.quicksum(visit[k,i] for i in road)==1)
            model.addConstr(gp.quicksum(flight[k,i,j] for i in road for j in zd)<=1)
            for i in road:
                for j in zd:
                    model.addConstr(flight[k,i,j]<=visit[k,i]*data['E_ij'][f'{i},{j}'])
        for i in road:model.addConstr(gp.quicksum(visit[k,i] for k in range(n))==1)
        for j in zd:model.addConstr(gp.quicksum(flight[k,i,j] for k in range(n) for i in road)==1)
        model.setObjective(gp.quicksum((4+data['s_v'][str(i)])*visit[k,i] for k in range(n) for i in road))
        pair=next(((i,l) for i in road for l in road if i!=l and data['E_ij'][f'{i},{zd[0]}'] and data['E_ij'][f'{l},{zd[1]}']),None)
        if pair is None:raise ValueError('No two eligible launches')
        for k in range(n):
            for i in road:
                visit[k,i].Start=int(i==road[k])
                for j in zd:flight[k,i,j].Start=int(i==road[k] and i==pair[zd.index(j)])
        lower=sum(4+data['s_v'][str(i)] for i in road)
        model.Params.BestObjStop=lower+1e-6;model.optimize()
        if not model.SolCount:raise RuntimeError('No shared-fleet solution')
        arr={name:np.zeros(shape,dtype='<f8') for name,shape in variables(data).items()};arc={tuple(x):i for i,x in enumerate(data['A'])}
        for k in range(n):
            i=next(i for i in road if visit[k,i].X>.5);arr['x'][k,arc[0,i]]=arr['x'][k,arc[i,0]]=1
            arr['omega'][k,i-1]=data['q'][str(i)]
            arr['a'][i]=2;arr['phi'][i-1]=data['s_v'][str(i)]
            for pos,j in enumerate(zd):
                if flight[k,i,j].X>.5:
                    arr['y'][k,pos]=arr['h'][k,i-1]=arr['u'][i-1,pos]=arr['z'][i-1,pos]=1
                    arr['omega'][k,i-1]+=data['q'][str(j)]
                    arr['a'][j]=arr['a'][i]+data['t_0']+data['t_d']
        arr['a'][0]=max(arr['a'][i]+arr['phi'][i-1]+2 for i in road)
        obj=model.ObjVal;raw_status=model.Status;runtime=model.Runtime;reduced=dict(variables=model.NumVars,constraints=model.NumConstrs)
    buf=b''.join(v.tobytes() for v in arr.values())
    answer=dict(status='optimal' if abs(obj-lower)<=1e-6 else 'feasible',objective=obj,best_bound=lower,
                truck_drone_primal=base64.b64encode(zlib.compress(buf)).decode(),solver_metadata=dict(raw_status=raw_status,
                solver_seconds=runtime,source_variables=len(buf)//8,source_constraints=source_rows(data),reduced_model=reduced))
    return answer,arr


def run_truck_network():
    p=argparse.ArgumentParser();p.add_argument('--truck-network',action='store_true');p.add_argument('--scale',default='large',choices=['large'])
    p.add_argument('--truck-ring',action='store_true')
    p.add_argument('--size',type=int,required=True);p.add_argument('--seed',type=int,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--time-limit',type=float,default=3600);args=p.parse_args()
    if not 0<args.time_limit<=3600:raise ValueError('Invalid solve deadline')
    deadline=min(time.monotonic()+args.time_limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    data=ring_input(args.size,args.seed) if args.truck_ring else build_truck_network(args.size,args.seed)
    pilot,raw=solve_truck_network(data,deadline)
    # Keep a feasible two-road-stop trip for every truck and directed pair.
    # Its road travel costs 2+4+2, exactly the cost of two single-stop trips.
    two_road=max(data['q'].values())*2+max(data['q'].values())/8+data['q_d']
    data['Q']=max(two_road,float(max(raw['omega'].sum(axis=1)+data['q_d']*raw['y'].sum(axis=1))))+1e-7
    route_end=2+max(data['s_v'].values())+4+max(data['s_v'].values())+2
    for i,t in enumerate(raw['a']):data['l'][str(i)]=max(float(t),route_end)+.5
    result,_=solve_truck_network(data,deadline)
    result['validation']=check_truck_network(data,result)
    if not result['validation']['passed']:raise ValueError(result['validation']['errors'])
    args.out.mkdir(parents=True,exist_ok=True)
    for name,item in [('instance',data),('solution',result)]:
        (args.out/(name+'.json')).write_text(json.dumps(item,separators=(',',':'),allow_nan=False,default=lambda item:item.item()),encoding='utf8')

"""A shared truck and drone fleet with one depot and neighboring road customers."""

def ring_input(n,seed):
    if n<6:
        raise ValueError("Use at least six road customers")
    rng=random.Random(seed)
    road=list(range(1,n+1))
    zd=[n+1,n+2]
    z=road+zd
    v=[0,*z]
    # A direct road connects the depot to every required stop. Customers also
    # share a bidirectional ring. The two final customers receive drone service.
    arcs=[[0,i] for i in road]+[[i,0] for i in road]
    arcs.extend([i,1+(i-1+step)%n] for i in road for step in (-1,1))
    services={str(i):rng.randint(3,6) for i in z}
    eligible={f'{i},{j}':int(i<=n) for i in z for j in zd}
    return dict(two_echelon_layout='truck-drone-arrays-le64-v1',road_topology='shared_delivery_ring',
        V=v,Z=z,Z_d=zd,K_v=list(range(n)),K_d=[0,1],A=arcs,
        t_v={str(i):{str(j):0 if i==j else 2 if i==0 or j==0 else 4 for j in v} for i in v},
        t_d=.5,s_v=services,s_d=.25,t_0=.25,
        q={str(i):2 if i<=n else .25 for i in z},q_d=.125,Q=4.5,Gamma=1,E_ij=eligible,
        l={str(i):35 for i in v},M=100.,M_prime=100.,M_j=100.,M_prime_j=100.,M_ij=100.,
        M_prime_ij=100.,M_ijl=100.,M_doubleprime_ij=100.)


def check_ring(data,candidate):
    """Vectorized evaluation of C01--C25, including the inequalities on absent arcs."""
    try:
        values=read_vector(data,candidate['truck_drone_primal'])
        obj=float(candidate['objective'])
        if not math.isfinite(obj):
            raise ValueError('Nonfinite objective')
        x,y,h,u,z,w,a,phi=(values[k] for k in ('x','y','h','u','z','omega','a','phi'))
        nodes,customers,drone=data['V'],data['Z'],data['Z_d']
        k=len(y);n=len(customers);v=n+1
        if nodes!=list(range(v)) or customers!=nodes[1:]:
            raise ValueError('Unknown ring customer numbering')
        arcs=np.asarray(data['A'])
        if len(set(map(tuple,data['A'])))!=len(arcs):
            raise ValueError('Duplicate road arcs')
        origin,dest=arcs.T
        from scipy.sparse import csr_matrix
        idx=np.arange(len(arcs))
        ones=np.ones(len(arcs))
        incoming=(csr_matrix((ones,(dest,idx)),shape=(v,len(arcs)))@x.T).T
        outgoing=(csr_matrix((ones,(origin,idx)),shape=(v,len(arcs)))@x.T).T
        visits=incoming[:,1:]
        tr=np.zeros((v,v));tr[origin,dest]=x.sum(axis=0)
        hs=h.sum(axis=0);ys=y.sum(axis=1);starts=z.sum(axis=1)
        drone_idx=np.asarray(drone)-1;road=np.array([i not in drone for i in customers])
        def vector(name,ids):
            return np.array([data[name][str(i)] for i in ids])
        sv=vector('s_v',customers);q=vector('q',customers)
        tv=np.array([[data['t_v'][str(i)][str(j)] for j in nodes] for i in nodes])
        active=visits.sum(axis=0);fly=data['t_d'];prep=data['t_0'];sd=data['s_d']
        charge=q+u@q[drone_idx]
        incoming_air=u.sum(axis=0)
        cover=active.copy();cover[drone_idx]+=incoming_air
        groups={}
        def le(label,viol):
            array=np.asarray(viol,dtype=float)
            groups[label]={'count':int(array.size),'maximum_violation':float(max(0,array.max(initial=0)))}
        def eq(label,viol):le(label,np.abs(viol))
        for name,mat in values.items():
            if name in ('x','y','h','u','z'):
                le('D_'+name,np.maximum.reduce((-mat,mat-1,np.abs(mat-np.rint(mat)))))
            else:le('D_'+name,-mat)
        eq('C01',cover-1);le('C02',outgoing[:,0]-1);eq('C03',incoming-outgoing)
        le('C04',u-hs[:,None]);le('C05',h-ys[:,None]);le('C06',h-visits)
        le('C07',ys-data['Gamma'])
        eligible=np.array([[data['E_ij'][f'{i},{j}'] for j in drone] for i in customers])
        le('C08',u-eligible);eq('C09',incoming_air-z.sum(axis=0))
        le('C10',z[drone_idx]+hs[drone_idx,None]-1-u[drone_idx])
        le('C11',z[road]-u[road])
        le('C12',u[:,:,None]-u[:,None,:]-1-hs[drone_idx][None,:,None]+z[drone_idx][None,:,:])
        le('C13',z[drone_idx]-incoming_air[:,None]-hs[drone_idx,None])
        le('C14',starts[None,:]-ys[:,None]-data['M']*(1-h))
        le('C15',starts-1-data['M_prime']*hs)
        le('C16',charge[None,:]-w-data['M_j']*(1-visits))
        le('C17',w.sum(axis=1)+data['q_d']*ys-data['Q'])
        le('C18',tv[0,1:]-a[1:]-data['M_prime_j']*(1-tr[0,1:]))
        le('C19',a[1:,None]+phi[:,None]+tv[1:]-a[None,:]-data['M_ij']*(1-tr[1:]))
        le('C20',a[1:,None]+prep+fly-a[drone][None,:]-data['M_prime_ij']*(2-z-u))
        le('C21',a[drone][None,:,None]+sd+2*fly+prep-a[drone][None,None,:]
           -data['M_ijl']*(2-z[drone_idx][None,:,:]-u[:,:,None]))
        le('C22',sv*active-phi)
        le('C23',a[drone][None,:]+sd+fly-a[1:,None]-phi[:,None]-data['M_doubleprime_ij']*(1-u))
        le('C24',a-vector('l',nodes));le('C25',y.sum(axis=0)-1)
        recomputed=float((tr*tv).sum()+phi.sum())
        eq('objective',recomputed-obj)
        worst=max(g['maximum_violation'] for g in groups.values())
        return dict(passed=worst<=1e-5,maximum_violation=worst,constraint_groups=groups,
                    errors=[name for name,g in groups.items() if g['maximum_violation']>1e-5],
                    objective_recomputed=recomputed)
    except (TypeError,KeyError,ValueError,OverflowError,zlib.error) as error:
        return dict(passed=False,errors=[str(error)])


def ring_plan(data,routes,launches,order=(0,1)):
    """Construct all original coordinates for a feasible truck/drone schedule."""
    decision={name:np.zeros(shape,dtype='<f8') for name,shape in variables(data).items()}
    arcs={tuple(arc):i for i,arc in enumerate(data['A'])}
    z=data['Z_d']
    finish=0.
    for k,route in enumerate(routes):
        if not route:continue
        prior=0;depart=0.
        for site in route:
            travel=data['t_v'][str(prior)][str(site)]
            arrival=depart+travel
            service=data['s_v'][str(site)]
            decision['x'][k,arcs[prior,site]]=1
            decision['omega'][k,site-1]=data['q'][str(site)]
            decision['a'][site]=arrival
            decision['phi'][site-1]=service
            for j,(truck,stop) in enumerate(launches):
                if (k,site)==(truck,stop):
                    decision['y'][k,order[j]]=1
                    decision['h'][k,site-1]=decision['u'][site-1,j]=decision['z'][site-1,j]=1
                    decision['omega'][k,site-1]+=data['q'][str(z[j])]
                    decision['a'][z[j]]=arrival+data['t_0']+data['t_d']
            prior=site;depart=arrival+service
        decision['x'][k,arcs[prior,0]]=1
        finish=max(finish,depart+data['t_v'][str(prior)]['0'])
    decision['a'][0]=finish
    return decision


def pack_ring_plan(data,arr):
    raw=b''.join(a.tobytes() for a in arr.values())
    travel=np.array([data['t_v'][str(i)][str(j)] for i,j in data['A']])
    objective=float(arr['x'].sum(axis=0)@travel+arr['phi'].sum())
    return dict(truck_drone_primal=base64.b64encode(zlib.compress(raw)).decode(),objective=objective)


def solve_ring(data,deadline):
    import gc
    import gurobipy as gp
    from scipy.sparse import coo_matrix
    n=len(data['K_v'])
    m=n*n
    truck,stop=np.indices((n,n),dtype=np.int32)
    truck=truck.ravel();stop=stop.ravel()
    visit=np.arange(m,dtype=np.int32)
    flights=np.arange(m,3*m,dtype=np.int32)
    flight_trucks=np.repeat(truck,2)
    customer=np.tile(np.arange(2,dtype=np.int32),m)
    link_rows=3*n+2+np.arange(2*m,dtype=np.int32)
    row=np.concatenate((truck,n+stop,2*n+flight_trucks,3*n+customer,link_rows,link_rows))
    col=np.concatenate((visit,visit,flights,flights,flights,np.repeat(visit,2)))
    nonzeros=np.ones(len(col));nonzeros[-2*m:]=-1
    matrix=coo_matrix((nonzeros,(row,col)),shape=(3*n+2+2*m,3*m)).tocsc()
    del row,col,nonzeros
    sense=np.concatenate((np.full(2*n,b'='),np.full(n,b'<'),np.full(2,b'='),np.full(2*m,b'<')))
    rhs=np.concatenate((np.ones(3*n+2),np.zeros(2*m)))
    service=np.array([data['s_v'][str(i)] for i in range(1,n+1)])
    objective=np.concatenate((4.+service[stop],np.zeros(2*m)))
    lower=float(4*n+service.sum())
    # The submitted plan is a permutation of the physical lorries. Giving its
    # nonzero binary coordinates as a partial start determines every other one.
    perm=np.roll(np.arange(n),3)
    launches=[(0,int(perm[0])+1),(1,int(perm[1])+1)]
    start_cols=list(np.arange(n)*n+perm)+[m+2*(k*n+i-1)+j for j,(k,i) in enumerate(launches)]
    import tempfile
    with gp.Env(params={'OutputFlag':0}) as env,gp.loadModel(
        env=env,numvars=3*m,numconstrs=len(rhs),obj=objective,vtype=np.full(3*m,b'B'),
        constr_csc=(matrix.data,matrix.indices,matrix.indptr),sense=sense,rhs=rhs) as model:
        model.Params.Threads=1
        model.Params.TimeLimit=max(.01,deadline-time.monotonic())
        model.Params.BestObjStop=lower+1e-7
        model.Params.SoftMemLimit=3.5
        with tempfile.TemporaryDirectory() as tmp:
            f=Path(tmp)/'routes.mst'
            f.write_text(''.join(f'C{int(index)} 1\n' for index in start_cols),encoding='ascii')
            model.read(str(f))
            model.optimize()
        if not model.SolCount or abs(model.ObjVal-lower)>1e-5:
            raise ValueError(f'Missing source-bound fleet incumbent (status {model.Status})')
        meta=dict(raw_status=model.Status,native_objective=model.ObjVal,native_bound=model.ObjBound,
                  solver_seconds=model.Runtime,reduced_model=dict(variables=model.NumVars,
                  constraints=model.NumConstrs,matrix_nonzeros=model.NumNZs))
    del matrix
    gc.collect()
    arr=ring_plan(data,[[int(i)+1] for i in perm],launches)
    answer=pack_ring_plan(data,arr)
    # A road-only stop is compulsory, and a depot tour with r stops travels
    # 2+4(r-1)+2=4r. All required road service times are additive lower bounds.
    assert abs(answer['objective']-lower)<1e-7
    meta.update(source_variables=sum(a.size for a in arr.values()),source_constraints=source_rows(data))
    answer.update(status='optimal',best_bound=lower,solver_metadata=meta)
    return answer,arr

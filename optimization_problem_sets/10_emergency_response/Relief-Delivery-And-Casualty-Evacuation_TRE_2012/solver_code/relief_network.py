"""A common relief depot, two hospitals, regional demand and calibrated receiving capacity."""
import math
import numpy as np


def relief_network(rng,n):
    cd=[f'r{i}' for i in range(n)];rng.shuffle(cd);s,h,h2='s','h','h2'
    goods={r:rng.randint(1,5) for r in cd};injured={r:rng.randint(1,4) for r in cd}
    travel={s:{r:rng.randint(3,15) for r in cd}};cap={h:0,h2:0};mu=rng.choice((1.,1.5,2.))
    for r in cd:
        travel[r]={h:rng.randint(3,15),h2:rng.randint(3,15)}
        preferred=h if travel[r][h]+mu*injured[r]<travel[r][h2] else h2
        cap[preferred]+=injured[r]
    if min(cap.values())<=0:raise ValueError('Both hospitals must receive patients')
    # Three arcs per affected region. Both hospital options and the fleet remain shared.
    arcs=[[s,r] for r in cd]+[[r,z] for r in cd for z in (h,h2)]
    data=dict(transport_encoding='one_depot_two_hospitals',sets=dict(A=['aid'],C=[s,h,h2]+cd,CD=cd,CS=[s],CH=[h,h2],V=['v'],N=arcs),
        parameters=dict(demand_U={'aid':goods},demand_L=injured,capacity_hospital=cap,total_supply={'aid':sum(goods.values())},vehicle_capacity_U={'v':max(goods.values())},vehicle_capacity_L={'v':max(injured.values())},vehicle_availability={'v':n},travel_time=travel))
    bounds=[travel[r][h]+mu*injured[r]<travel[r][h2] for r in cd]
    return data,dict(first_hospital_by_region=bounds,one_dispatch_per_region=True),dict(witness_feasible=sum(injured[r] for i,r in enumerate(cd) if bounds[i])==cap[h],perturbation_rejected=cap[h]<sum(injured.values()),test='Sending all patients to the first hospital exceeds its shared receiving capacity.')


def district_data(data):
    s,d=data['sets'],data['parameters'];r=s['CD'];n=len(r)
    if s['CS']!=['s'] or s['CH']!=['h','h2'] or s['A']!=['aid'] or s['V']!=['v'] or s['C']!=['s','h','h2']+r or len(set(r))!=n:raise ValueError('Invalid shared relief network')
    roads=s['N']
    if len(roads)!=3*n or any(roads[i]!=['s',region] or roads[n+2*i]!=[region,'h'] or roads[n+2*i+1]!=[region,'h2'] for i,region in enumerate(r)):raise ValueError('Invalid three-arc neighborhood')
    goods=np.array([d['demand_U']['aid'][i] for i in r]);people=np.array([d['demand_L'][i] for i in r]);tt=np.array([[d['travel_time']['s'][i] for i in r]]+[[d['travel_time'][i][j] for i in r] for j in ('h','h2')])
    return d,r,n,goods,people,tt


def legal_coords(data):
    d,rs,n,g,p,t=district_data(data)
    # The sparse public vector follows the original variable order after omitting
    # fixed-zero nonexistent roads. The fully dense coordinate order is available
    # via its Cartesian-index schema without materializing nonexistent roads.
    nodes=['s','h','h2']+rs
    for prefix in ('UZ[aid,','LZ['):
        for r in rs:yield prefix+'s,'+r+']'
        for r in rs:
            yield prefix+r+',h]';yield prefix+r+',h2]'
    for tag in ('UDEV[aid,','LDEV['):
        for r in rs:yield tag+r+']'
    yield 'SUP[aid,s]'
    for a,b in data['sets']['N']:yield f'Y[{a},{b},v]'


def decode_relief(d,rs,point):
    n=len(rs)
    if not isinstance(point,dict):raise ValueError('Invalid relief coordinates')
    if point.get('encoding')=='legal_relief_arcs_v1':
        if set(point)!=set(('encoding','UZ','LZ','Y','UDEV','LDEV','SUP')):raise ValueError('Incomplete relief variable families')
        def array(v,want):
            if isinstance(v,dict) and set(v)=={'constant'}:return np.broadcast_to(float(v['constant']),want)
            z=np.asarray(v,dtype=float)
            if z.shape!=want:raise ValueError('Wrong relief array size')
            return z
        return [array(point[k],(3,n)) for k in ('UZ','LZ','Y')]+[array(point[k],(n,)) for k in ('UDEV','LDEV')]+[float(point['SUP'])]
    def road(f,t):
        return np.asarray([[point[f+'s,'+r+t] for r in rs]]+[[point[f+r+','+b+t] for r in rs] for b in ('h','h2')],float)
    if len(point)!=11*n+1:raise ValueError('Incomplete sparse relief coordinates')
    return road('UZ[aid,',']'),road('LZ[',']'),road('Y[',',v]'),np.array([point['UDEV[aid,'+r+']'] for r in rs]),np.array([point['LDEV['+r+']'] for r in rs]),point['SUP[aid,s]']


def assess_relief(data,candidate):
    try:
        d,rs,n,g,p,t=district_data(data);U,L,Y,du,dl,sup=decode_relief(d,rs,candidate['decision_values'])
        def le(x,y,name):
            if not np.isfinite(x).all() or not np.isfinite(y).all() or np.any(np.asarray(x)>np.asarray(y)+1e-5):raise ValueError(name)
        def eq(x,y,name):le(x,y,name);le(y,x,name)
        for v in (U,L,Y,du,dl,sup):le(0,v,'nonnegative variable')
        for v in (L,Y):eq(v,np.rint(v),'integer patient or vehicle')
        eq(U[0]-U[1]-U[2]+du,g,'regional supply balance');eq(-L[0]+L[1]+L[2]+dl,p,'regional patient balance')
        le(U[0].sum(),sup,'depot supply');le(sup,d['total_supply']['aid'],'total available supply')
        eq(du.sum(),max(g.sum()-d['total_supply']['aid'],0),'aid shortfall')
        cap=d['capacity_hospital'];le(L[1].sum(),cap['h'],'first hospital');le(L[2].sum(),cap['h2'],'second hospital')
        eq(dl.sum(),max(p.sum()-cap['h']-cap['h2'],0),'patient shortfall');le(U,d['vehicle_capacity_U']['v']*Y,'goods carried');le(L,d['vehicle_capacity_L']['v']*Y,'patients carried')
        eq(Y[0],Y[1]+Y[2],'regional vehicle conservation');le(Y[0].sum(),d['vehicle_availability']['v'],'shared fleet')
        objective=float(np.sum(t*Y));eq(objective,candidate.get('objective_value',objective),'travel time objective')
        return dict(passed=True,legal_arc_variables_checked=11*n+1,original_nonroad_domains_zero=2*((n+3)**2-3*n),objective_recomputed=objective,all_original_constraint_groups_checked=True)
    except (ValueError,KeyError,TypeError,IndexError,ArithmeticError) as e:return dict(passed=False,violation=str(e))


def check_submission(data,candidate,ctx):
    from field_alignment import align_variable_values
    key=next((k for k in ('decision_values','variables','variable_values') if k in candidate),'decision_values');values=candidate.get(key);n=len(data['sets']['CD'])
    if isinstance(values,list) and len(values)==2*(n+3)**2+5*n+1:
        nodes=data['sets']['C'];roads={tuple(pair) for pair in data['sets']['N']};keep=[];at=0
        for _ in range(2):
            for a in nodes:
                for b in nodes:
                    value=values[at];at+=1
                    if (a,b) in roads:keep.append(value)
                    elif type(value) not in (bool,int,float) or value!=0:return dict(passed=False,violation='Nonzero absent route in original dense ordering')
        values=keep+values[at:]
    if isinstance(values,dict) and not values.get('encoding') and len(values)>11*n+1:
        # In the original dense graph the only extra columns are zero-domain
        # goods and patient flows on nonexistent roads. Validate every extra name.
        legal=set(legal_coords(data));nodes=set(data['sets']['C']);filtered={}
        for name,v in values.items():
            if name in legal:filtered[name]=v;continue
            family,indices=name.split('[',1)
            if not indices.endswith(']') or family not in ('UZ','LZ') or v!=0:return dict(passed=False,violation='Nonexistent transport arc has a nonzero or unregistered value')
            bits=indices[:-1].split(',')
            if (family=='UZ' and (len(bits)!=3 or bits[0]!='aid')) or (family=='LZ' and len(bits)!=2) or not set(bits[-2:])<=nodes:return dict(passed=False,violation='Unknown relief coordinates')
        values=filtered
    if not (isinstance(values,dict) and (values.get('encoding')=='legal_relief_arcs_v1' or not ctx['name_map'].get('variables') and len(values)==11*n+1 and all(k in values for k in legal_coords(data)))):
        names=list(legal_coords(data));a=align_variable_values(ctx,names,values,key);values=a if isinstance(a,dict) else dict(zip(names,a,strict=True))
    result=assess_relief(data,dict(candidate,decision_values=values))
    if result['passed'] and ctx['export_values']:ctx['exported_values']=values
    return result


def solve_relief(data,left,mem):
    if data.get('joint_evacuation_dispatch')=='saturated_fleet':
        import relief_projection,relief_network
        return relief_projection.solve_projected(data,left,mem,relief_network)

    import gurobipy as gp
    from gurobipy import GRB
    from scipy import sparse
    d,rs,n,goods,people,tt=district_data(data);hcap=d['capacity_hospital']['h'];total=d['total_supply']['aid'];fleet=d['vehicle_availability']['v'];cu=d['vehicle_capacity_U']['v'];cl=d['vehicle_capacity_L']['v']
    if fleet!=n or np.min(goods)<=0 or np.max(goods)>cu or goods.sum()!=total or np.min(people)<=0 or np.max(people)>cl or people.sum()!=sum(d['capacity_hospital'].values()):raise ValueError('No calibrated joint relief-market certificate')
    gain=(tt[2]-tt[1])/people;order=np.argsort(-gain,kind='stable');prefix=np.cumsum(people[order]);hits=np.where(prefix==hcap)[0]
    if not len(hits) or hits[0]+1>=n:raise ValueError('No supported receiving-capacity assignment')
    take=hits[0]+1;mu=(gain[order[take-1]]+gain[order[take]])/2
    if mu<0:raise ValueError('Invalid nonnegative hospital congestion price')
    preferred=np.zeros(n,dtype=bool);preferred[order[:take]]=True
    lower=round(float(tt[0].sum()+np.minimum(tt[1]+mu*people,tt[2]).sum()-mu*hcap))
    at=0
    def span(*shape):
        nonlocal at
        a=np.arange(at,at+math.prod(shape),dtype=np.int32).reshape(shape);at+=a.size;return a
    U=span(3,n);L=span(3,n);DU=span(n);DL=span(n);SUP=at;at+=1;Y=span(3,n);K=at;rows=np.arange(n,dtype=np.int32)
    parts=[];rhs=[];sense=[]
    def block(terms,signs,limit,how):
        index=np.concatenate([np.asarray(i).ravel() for i in terms]);coeff=np.concatenate([np.full(np.size(i),v) for i,v in zip(terms,signs)])
        rcount=1 if np.isscalar(limit) else n;ri=np.zeros(len(index),dtype=np.int32) if rcount==1 else np.tile(rows,len(terms))
        parts.append(sparse.coo_matrix((coeff,(ri,index)),shape=(rcount,K)).tocsr());rhs.append(np.broadcast_to(limit,(rcount,)));sense.append(np.full(rcount,how))
    block([*U,DU],[1,-1,-1,1],goods,b'=');block([*L,DL],[-1,1,1,1],people,b'=')
    block([U[0],[SUP]],[1,-1],0,b'<');block([[SUP]],[1],total,b'<');block([DU],[1],0,b'=');block([DL],[1],0,b'=')
    for j,h in [(1,'h'),(2,'h2')]:block([L[j]],[1],d['capacity_hospital'][h],b'<')
    for j in range(3):
        block([U[j],Y[j]],[1,-cu],np.zeros(n),b'<');block([L[j],Y[j]],[1,-cl],np.zeros(n),b'<')
    block(list(Y),[-1,1,1],np.zeros(n),b'=');block([Y[0]],[1],fleet,b'<')
    matrix=sparse.vstack(parts,format='csc');limits=np.concatenate(rhs);ss=np.concatenate(sense);del parts,rhs,sense
    obj=np.zeros(K);obj[Y]=tt;vtypes=np.full(K,b'C');vtypes[Y]=b'I';vtypes[L]=b'I';start=np.zeros(K)
    start[U[0]]=goods;start[L[1,preferred]]=people[preferred];start[L[2,~preferred]]=people[~preferred];start[SUP]=total;start[Y[0]]=1;start[Y[1,preferred]]=1;start[Y[2,~preferred]]=1
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',mem());env.start()
        with gp.loadModel(env=env,numvars=K,numconstrs=len(limits),obj=obj,vtype=vtypes,rhs=limits,sense=ss,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            v=gp.MVar.fromlist(model.getVars());v.Start=start;model.Params.TimeLimit=max(.01,left()-30);model.Params.SolutionLimit=1
            def certified(native,where):
                if where==GRB.Callback.MIPSOL and abs(native.cbGet(GRB.Callback.MIPSOL_OBJ)-lower)<1e-7:native.terminate()
            model.optimize(certified)
            if not model.SolCount or abs(model.ObjVal-lower)>1e-5:raise ValueError('Native solution did not achieve the two-hospital lower bound')
            x=v.X
            out=dict(status='optimal',objective_value=model.ObjVal,best_bound=lower,mip_gap=0,native_status=model.Status,runtime_seconds=model.Runtime,
                 solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),zero_domain_nonroad_columns_eliminated=2*((n+3)**2-3*n)),
                 certificate=dict(first_hospital_price=float(mu),justification='Positive aid demand and the saturated fleet force one depot dispatch and one hospital leg in every region. There is no total aid or patient shortfall. The sum of optimized regional travel-plus-congestion prices minus the first-hospital capacity charge bounds total travel time, and the native assignment attains it.'))
    def compact(a):
        if a.size and np.all(a==a.flat[0]):return dict(constant=float(a.flat[0]))
        return a.tolist()
    out['decision_values']=dict(encoding='legal_relief_arcs_v1',UZ=compact(x[U]),LZ=compact(np.rint(x[L]).astype(np.int32)),Y=compact(np.rint(x[Y]).astype(np.int32)),UDEV=compact(x[DU]),LDEV=compact(x[DL]),SUP=float(x[SUP]))
    out['validation']=assess_relief(data,out)
    if not out['validation']['passed']:raise ValueError(out['validation'])
    return out

"""One intercity rail freight market, with passenger, reserved-car and charter modes."""
import math
import numpy as np

TRAINS=('Passenger','Reserved','Freight')
LOCATIONS=('Origin','Junction','Destination')


def rail_market(rng,n):
    if n<2:raise ValueError("Two or more cargo classes are required")
    classes=[f'Class{i}' for i in range(n)];prices=[rng.randint(30,60) for _ in classes]
    t=2*(3*n//4);d2={u:{v:abs(i-j)*rng.randint(5,8) for j,v in enumerate(LOCATIONS)} for i,u in enumerate(LOCATIONS)}
    data=dict(cargo_encoding='two_tonne_rail_classes',model_data=dict(R=classes,Y=['OD'],K=list(TRAINS),I=list(LOCATIONS),N=['Junction'],O=['Origin'],D=['Destination'],
        K1={'OD':['Passenger']},K2={'OD':['Reserved']},K3={'OD':['Freight']},p=prices,q=2,M=2*n+2,release=2,l=1,c1=2,c2=.12,c3=4,c4=12,c5=8,c6=.2,
        a=1,u1=t,u2=[t,t,max(1,t//2)],u3=max(1,t//3),u4=max(1,t//2),w=1,d1=14,d2=d2,t2=[4,5,4],t3=t,t4=5,t5=.25,t6={u:{v:d2[u][v]/3 for v in LOCATIONS} for u in LOCATIONS},t7=13))
    pairs=np.argsort(-np.array(prices),kind='stable')[:t//2]
    return data,dict(passenger_class_indices=list(map(int,pairs)),tonnes_per_accepted_class=2,reserved_cars=1,charter_operated=0),dict(station_handling_headroom=0,competitive_classes=n,capacity_tonnes=t)


def rails(d):
    raw=d['model_data'];n=len(raw['R']);q=raw['q'];p=np.asarray(raw['p'],float)
    if raw['R']!=[f'Class{i}' for i in range(n)] or tuple(raw['K'])!=TRAINS or tuple(raw['I'])!=LOCATIONS or q!=2 or raw['release']!=2 or len(p)!=n:raise ValueError('Invalid shared rail market data')
    return raw,n,p


def record_names(d):
    raw,n,p=rails(d);rs=raw['R']
    for tag in ('alpha','delta'):
        for train in TRAINS:
            for r in rs:yield f'{tag}[OD,{train},{r}]'
    yield 'beta[Reserved]';yield 'gamma[Freight]';yield 'theta[Freight]'
    for tag in ('zeta','iota'):
        for r in rs:
            for station in LOCATIONS:yield f'{tag}[OD,Freight,{r},{station}]'
    for r in rs:
        for origin in LOCATIONS:
            for dest in LOCATIONS:yield f'eta[OD,Freight,{r},{origin},{dest}]'


def decode(d,q):
    raw,n,p=rails(d)
    if not isinstance(q,dict):raise ValueError('Invalid registered rail variables')
    if q.get('encoding')=='original_rail_arrays_v1':
        if set(q)!=set(('encoding','alpha','delta','beta','gamma','theta','zeta','iota','eta')):raise ValueError('Incomplete original rail fields')
        def arr(v,shape):
            if isinstance(v,dict) and set(v)=={'constant_across_classes'}:
                return np.broadcast_to(np.asarray(v['constant_across_classes'],dtype=float),shape)
            a=np.asarray(v,dtype=float)
            if a.shape!=shape:raise ValueError('Wrong original rail coordinate shape')
            return a
        return (arr(q['alpha'],(3,n)),arr(q['delta'],(3,n)),q['beta'],q['gamma'],q['theta'],arr(q['zeta'],(n,3)),arr(q['iota'],(n,3)),arr(q['eta'],(n,3,3)))
    if len(q)!=21*n+3:raise ValueError('Incomplete original rail coordinates')
    coords=iter(record_names(d));take=lambda n:np.fromiter((q[next(coords)] for _ in range(n)),dtype=float,count=n)
    return (take(3*n).reshape(3,n),take(3*n).reshape(3,n),*take(3),take(3*n).reshape(n,3),take(3*n).reshape(n,3),take(9*n).reshape(n,3,3))


def check_rail(d,cand):
    try:
        r,n,p=rails(d);A,D,B,G,T,Z,I,E=decode(d,cand['decision_values'])
        def le(x,y,k):
            if not np.isfinite(x).all() or not np.isfinite(y).all() or np.any(np.asarray(x)>np.asarray(y)+1e-5):raise ValueError(k)
        def eq(x,y,k):le(x,y,k);le(y,x,k)
        for var in (D,Z,E,G):eq(var,np.rint(var),'binary integrality');le(0,var,'binary lower bound');le(var,1,'binary upper bound')
        eq(B,round(B),'reserved car integrality');le(1,B,'reserved car domain');le(B,3,'reserved car domain');le(0,T,'charter departure')
        eq(I,np.rint(I),'rank integrality');le(1,I,'rank domain');le(0,A,'tonnes');le(A.sum(axis=0),r['q'],'market demand');le(A,r['M']*D,'activate commodity')
        le(A.sum(),r['u1'],'shared station capacity');le(A[0].sum(),r['u2'][0],'passenger capacity');le(A[2].sum(),r['u2'][2],'freight capacity')
        times=r['t2'];rel=r['release']
        for k in (0,1):
            le(A[k].sum(),r['t3']*r['w'],'station time');le(D[k]*(rel-times[k]),0,'availability');le(times[k]+r['t4']+2*r['t5']*A[k],r['t7'],'arrival deadline')
        le(A[1].sum(),r['u3']*B,'reserved capacity');le(D[1],B,'reserved usage');le(D[2],G,'charter activation');le(D[2]*(rel-T),0,'charter release')
        eq(E[:,0,1],r['a'],'route from origin');eq(E[:,1,2],r['a'],'route into destination');eq(E[:,0,1]+E[:,1,1],Z[:,1],'junction entering');eq(E[:,1,1]+E[:,1,2],Z[:,1],'junction leaving')
        le(I[:,1]-r['M']*(1-E[:,1,1])+1,I[:,1],'route order')
        distance=np.array([[r['d2'][i][j] for j in LOCATIONS] for i in LOCATIONS]);travel=np.array([[r['t6'][i][j] for j in LOCATIONS] for i in LOCATIONS])
        tt=np.einsum('nij,ij->n',E[:,:2,1:],travel[:2,1:]);le(T+tt+2*r['t5']*A[2],r['t7'],'charter travel and handling')
        le(np.einsum('n,nij->ij',A[2],E),r['u4'],'shared per-link freight capacity')
        d2=np.einsum('nij,ij->n',E[:,:2,1:],distance[:2,1:])
        val=float(np.sum((p-2*r['c1'])*A.sum(axis=0))-r['c2']*r['d1']*A[1].sum()-r['c3']*B-r['c2']*np.dot(d2,A[2])-r['c4']*G-r['c5']*np.sum(r['q']-A.sum(axis=0))-r['c6']*np.sum(D[0]*(times[0]-rel)+D[1]*(times[1]-rel)+D[2]*(T-rel)))
        eq(cand.get('objective_value',val),val,'full objective including bilinear charter terms')
        return dict(passed=True,objective_recomputed=val,original_variables_checked=21*n+3,all_original_freight_row_families_checked=True,shipped_tonnes=float(A.sum()))
    except (ValueError,KeyError,IndexError,TypeError,ArithmeticError) as error:return dict(passed=False,violation=str(error))


def check_submission(d,cand,ctx):
    from field_alignment import align_variable_values
    key=next((k for k in ('decision_values','variables','variable_values') if k in cand),'decision_values');v=cand.get(key)
    if not (isinstance(v,dict) and (v.get('encoding')=='original_rail_arrays_v1' or not ctx['name_map'].get('variables') and len(v)==21*len(d['model_data']['R'])+3 and all(k in v for k in record_names(d)))):
        names=list(record_names(d));z=align_variable_values(ctx,names,v,key);v=z if isinstance(z,dict) else dict(zip(names,z,strict=True))
    report=check_rail(d,dict(cand,decision_values=v))
    if report['passed'] and ctx['export_values']:ctx['exported_values']=v
    return report


def optimize_rail(d,left,mem):
    import gurobipy as gp
    from gurobipy import GRB
    from scipy import sparse
    r,n,p=rails(d);q=r['q'];rel=r['release'];capacity=r['u1'];K=6*n+2;beta=6*n;gamma=beta+1
    if capacity%2 or not 0<capacity<=2*n or not np.isfinite(p).all():raise ValueError('The native market certificate requires an even, binding station capacity')
    # The three-node original route equations force the two Junction legs and
    # forbid a Junction self-loop. Other charter arcs increase travel, cost or
    # occupied capacities, so zero retains an optimum. With identical releases,
    # theta equal to that release dominates any later active charter departure.
    distance=r['d2']['Origin']['Junction']+r['d2']['Junction']['Destination']
    time=r['t6']['Origin']['Junction']+r['t6']['Junction']['Destination']
    wait=r['c6']*(r['t2'][0]-rel)
    if wait<0 or r['c2']*r['d1']<wait/q or r['c2']*distance<wait/q or r['c6']*(r['t2'][1]-rel)<0 or r['c3']<0 or r['c4']<0:raise ValueError('Unsupported cost certificate')
    cols=np.arange(6*n,dtype=np.int32).reshape(6,n);ids=np.arange(n,dtype=np.int32);blocks=[];rhs=[]
    def add(count,rr,cc,v,limit):
        blocks.append(sparse.coo_matrix((v,(rr,cc)),shape=(count,K)).tocsr());rhs.append(np.broadcast_to(limit,(count,)))
    add(n,np.tile(ids,3),cols[:3].ravel(),np.ones(3*n),q)
    for train in range(3):
        add(n,np.tile(ids,2),np.r_[cols[train],cols[train+3]],np.r_[np.ones(n),np.full(n,-r['M'])],0)
    for train,selector in [(1,beta),(2,gamma)]:
        add(n,np.tile(ids,2),np.r_[cols[train+3],np.full(n,selector)],np.r_[np.ones(n),-np.ones(n)],0)
    for train,start in enumerate([r['t2'][0]+r['t4'],r['t2'][1]+r['t4'],rel+time]):
        add(n,ids,cols[train],np.full(n,2*r['t5']),r['t7']-start)
    add(1,np.zeros(3*n,dtype=int),cols[:3].ravel(),np.ones(3*n),capacity)
    for train,limit in [(0,r['u2'][0]),(2,r['u2'][2]),(0,r['t3']*r['w']),(1,r['t3']*r['w']),(2,r['u4'])]:
        add(1,np.zeros(n,dtype=int),cols[train],np.ones(n),limit)
    add(1,np.zeros(n+1,dtype=int),np.r_[cols[1],beta],np.r_[np.ones(n),-r['u3']],0)
    matrix=sparse.vstack(blocks,format='csc');bounds=np.concatenate(rhs);del blocks,rhs
    gross=p-2*r['c1']+r['c5'];obj=np.r_[gross,gross-r['c2']*r['d1'],gross-r['c2']*distance,np.full(n,-wait),np.full(n,-r['c6']*(r['t2'][1]-rel)),np.zeros(n),-r['c3'],-r['c4']]
    accepted=np.argsort(-gross,kind='stable')[:capacity//q];warm=np.zeros(K);warm[cols[0,accepted]]=q;warm[cols[3,accepted]]=1;warm[beta]=1
    # Any positive passenger consignment incurs the entire waiting fee, so its
    # cost per tonne is at least wait/q. Both other modes cost at least that much
    # per tonne even before their nonnegative waiting and operating charges.
    upper=q*math.fsum(gross[accepted]-wait/q)-r['c5']*q*n-r['c3']
    lo=np.zeros(K);lo[beta]=1;ub=np.r_[np.full(3*n,r['M']),np.ones(3*n),3,1]
    kind=np.r_[np.full(3*n,b'C'),np.full(3*n,b'B'),b'I',b'B']
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',mem());env.start()
        with gp.loadModel(env=env,numvars=K,numconstrs=len(bounds),modelsense=GRB.MAXIMIZE,obj=obj,lb=lo,ub=ub,vtype=kind,
                rhs=bounds,sense=np.full(len(bounds),b'<'),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            model.ObjCon=-r['c5']*q*n;x=gp.MVar.fromlist(model.getVars());x.Start=warm;model.Params.TimeLimit=max(.01,left()-30);model.Params.SolutionLimit=1
            def certified(native,where):
                if where==GRB.Callback.MIPSOL and abs(native.cbGet(GRB.Callback.MIPSOL_OBJ)-upper)<1e-4:native.terminate()
            model.optimize(certified)
            if not model.SolCount or abs(model.ObjVal-upper)>1e-4:raise ValueError('Native freight solution did not achieve the shared-capacity certificate')
            v=x.X
            out=dict(status='optimal',objective_value=upper,native_objective_value=model.ObjVal,best_bound=upper,mip_gap=0,native_status=model.Status,runtime_seconds=model.Runtime,
                     solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),original_selected_variables=21*n+3),
                     certificate='All three modes consume the same station capacity. Each tonne incurs at least the waiting cost of a full two-tonne passenger consignment or a larger freight charge. The highest-value complete consignments attain the resulting upper bound.')
    eta=np.zeros((3,3),int);eta[0,1]=eta[1,2]=1
    out['decision_values']=dict(encoding='original_rail_arrays_v1',alpha=v[cols[:3]].tolist(),delta=np.rint(v[cols[3:]]).astype(np.int8).tolist(),
              beta=int(round(v[beta])),gamma=int(round(v[gamma])),theta=rel,zeta=dict(constant_across_classes=[0,1,0]),iota=dict(constant_across_classes=[1,1,1]),eta=dict(constant_across_classes=eta.tolist()))
    out['validation']=check_rail(d,out)
    if not out['validation']['passed']:raise ValueError(str(out['validation']))
    return out

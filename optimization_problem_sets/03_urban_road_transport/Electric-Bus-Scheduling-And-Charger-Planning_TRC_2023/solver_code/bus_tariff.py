"""Represent the original minute-of-day charging decisions and every physical timing constraint on a refined tariff grid."""
import copy
import math
import numpy as np
from scipy import sparse


def refine_tariff(d,parts):
    old=list(d['N']);assert old==list(range(1,25)) and 1<=parts<=60
    slots=list(range(1,24*parts+1));price,starting,ending,hourly={},{},{},{}
    for n in slots:
        hour=old[(n-1)//parts];j=(n-1)%parts
        lo=d['q'][str(hour)];step=(d['q_next'][str(hour)]-lo)/parts
        price[str(n)]=dict(d['p'][str(hour)])
        starting[str(n)]=lo+j*step;ending[str(n)]=lo+(j+1)*step
        hourly[str(n)]=str(hour)
    d['h']={k:{str(n):row[hourly[str(n)]]/parts for n in slots} for k,row in d['h'].items()}
    d.update(N=slots,q=starting,q_next=ending,p=price)


def static_model(data,core):
    d=data['model_data']
    shrink=dict(d,N=[1],q={'1':0.},q_next={'1':1440.},p={'1':dict.fromkeys(d['C'],0.)},
                h={k:{'1':sum(row.values())} for k,row in d['h'].items()})
    model=core.build_model(dict(total_trips=len(d['T']),model_data=shrink))
    obsolete=('row13lower_','row13upper_','row14_','row15_','start_once_','occupancy_after_start_','row20_units_','row21_')
    model.remove([rr for rr in model.getConstrs() if rr.ConstrName.startswith(obsolete)])
    model.remove([v for v in model.getVars() if v.VarName.startswith(('W[','V['))])
    model.update()
    return model


def source_data(data,archive):
    d=data['model_data'];stations=d['C'];trips=d['T'];N=d['N'];S=len(N)
    shape=(len(trips),len(stations),S);pairs=len(trips)*len(stations)
    warmW=np.zeros(shape,dtype='int8');warmG=np.zeros(shape);warmV=np.zeros(shape,dtype='int8')
    q=np.array([d['q'][str(n)] for n in N]);qn=np.array([d['q_next'][str(n)] for n in N])
    totals=np.zeros(shape[:2])
    for tr in archive['trip_schedule']:
        if not tr['charging_after']:continue
        c,start,finish,amount=tr['charging_after'];i=trips.index(tr['trip_id']);j=stations.index(c)
        z=min(S-1,np.searchsorted(q,start,side='right')-1);assert z>=0 and q[z]<=start+1e-5<=qn[z]+1e-5
        totals[i,j]=amount;warmW[i,j,z]=1;warmG[i,j,z]=amount
        cut=q<finish-1e-7;cut[:z]=False;warmV[i,j,cut]=1
    return totals,warmG,warmW,warmV


def row20_maximum(G,W,V,eligible,start,period_starts,selected,sigma,big_m):
    """For every monitored period, take the largest raw residual over its admissible preceding starts."""
    big_m=float(big_m)
    lhs=np.where(eligible,G/sigma+big_m*W,-np.inf)
    prefix=np.maximum.accumulate(lhs,axis=2)
    return start[:,:,None]+prefix-period_starts[None,None,:]-big_m*(V+2-selected[:,None,None])


def source_residuals(d,vals,arrays,static,threshold=1.e-5):
    """Replay original source equations on all charging slots and native static rows."""
    G,W,V=arrays;trips=d['T'];stations=d['C'];periods=d['N'];S=len(periods)
    starts=np.array([d['q'][str(n)] for n in periods]);ends=np.array([d['q_next'][str(n)] for n in periods])
    errors=[];worst=0.
    def test(label,v):
        nonlocal worst
        peak=float(np.asarray(v).max(initial=0.));worst=max(worst,peak)
        if peak>threshold and len(errors)<20:errors.append([label,peak])
    for name,arr in [('W',W),('V',V)]:
        test(name+' integrality',abs(arr-np.rint(arr)));test(name+' lower',-arr);test(name+' upper',arr-1)
    test('G lower',-G)
    val=[]
    for v in static.getVars():
        name=v.VarName
        if name.startswith('G['):
            i,slot,c=name[2:-1].split(',');val.append(G[trips.index(i),stations.index(c)].sum())
        else:val.append(vals[name])
    val=np.asarray(val)
    test('source static lower',np.array(static.getAttr('LB'))-val);test('source static upper',val-np.array(static.getAttr('UB')))
    vtype=np.array(static.getAttr('VType'));test('source integer variables',abs(val[vtype!='C']-np.rint(val[vtype!='C'])))
    actual=static.getA()@val-np.array(static.getAttr('RHS'));ss=np.array(static.getAttr('Sense'))
    test('source static equality',abs(actual[ss=='=']));test('source static upper',actual[ss=='<']);test('source static lower',-actual[ss=='>'])
    YY=np.array([[vals[f'Y[{i},{c}]'] for c in stations] for i in trips]);tau=np.array([[vals[f'tau[{i},{c}]'] for c in stations] for i in trips])
    base=np.array([[d['b'][i]+d['d'][i]+d['t_end'][i][c]+d['lambda'] for c in stations] for i in trips])
    start=tau+base*YY
    test('source row13 lower',(W@starts)-start);test('source row13 upper',start-(W@ends));test('source row14',(G-float(d['D_max'])*W).sum(axis=1))
    test('source row15',W.sum(axis=(1,2))-1);test('one start at selected station',abs(W.sum(axis=2)-YY));test('pretrip not finished',W*(ends[None,None,:]<base[:,:,None]))
    cumulative=np.cumsum(W,axis=2);test('after start',V-cumulative)
    cap=np.array([vals[f'A[{c}]'] for c in stations]);test('source row21',V.sum(axis=0)-cap[:,None])
    # The source emits one row for each admissible start n and each later period nn.
    # At nn its largest residual is the prefix maximum of G[n]/sigma + M*W[n].
    # This is exact on raw submitted floats, including near-integral slot indicators.
    eligible=ends[None,None,:]>=base[:,:,None]
    for k in d['K']:
        sel=np.array([sum(vals[f'X[{j},{i},{k}]'] for j in d['Tprime_i'][i]) for i in trips])
        test('source row20 '+k,row20_maximum(G,W,V,eligible,start,starts,sel,d['sigma'][k],d['M']))
    prices=np.array([[d['p'][str(n)][c] for n in periods] for c in stations])
    obj=float(static.ObjCon+np.array(static.getAttr('Obj'))@val+(G*prices[None,:,:]).sum())
    return {'passed':not errors,'max_residual':worst,'violations':errors,'objective_recomputed':obj}


def optimize_grid(data,archive,core,time_limit):
    import gurobipy as gp
    import time
    start=time.monotonic();d=data['model_data'];T=d['T'];C=d['C'];N=d['N'];K=d['K']
    P=len(T)*len(C);S=len(N);cells=P*S;shape=(len(T),len(C),S)
    ti=np.repeat(np.arange(len(T)),len(C));ci=np.tile(np.arange(len(C)),len(T))
    q=np.array([d['q'][str(n)] for n in N]);end=np.array([d['q_next'][str(n)] for n in N])
    if d['M']<max(end)+d['D_max']/min(d['sigma'].values()):raise ValueError('Source M does not justify compressed row 20')
    rates=np.array([[d['p'][str(n)][c] for n in N] for c in C])
    base=np.array([d['b'][T[i]]+d['d'][T[i]]+d['t_end'][T[i]][C[c]]+d['lambda'] for i,c in zip(ti,ci)])
    static=static_model(data,core)
    vs=static.getVars();global_count=len(vs);names=[v.VarName for v in vs];vi={n:i for i,n in enumerate(names)}
    w0,g0,v0,h0=[global_count+i*cells for i in range(4)];columns=h0+cells
    src=archive['variables'];totals,G,W,V=source_data(data,archive)
    old=dict(src)
    for i,t in enumerate(T):
        for c,st in enumerate(C):old[f'G[{t},1,{st}]']=totals[i,c]
    for c,st in enumerate(C):old[f'A[{st}]']=max(old[f'A[{st}]'],float(V[:,c,:].sum(axis=0).max()))
    start0=np.array([old[n] for n in names]);warm=np.r_[start0,W.ravel(),G.ravel(),V.ravel(),np.cumsum(W,axis=2).ravel()]
    warm_check=source_residuals(d,old,(G,W,V),static)
    if not warm_check['passed']:raise ValueError('Published schedule projection rejected: '+str(warm_check))
    del old
    m=gp.Model('electric_bus_charge_tariffs');m.Params.OutputFlag=0;m.Params.Threads=2
    ub=np.r_[static.getAttr('UB'),(end[None,:]>=base[:,None]).ravel(),np.full(cells,d['D_max']),np.ones(2*cells)]
    lb=np.r_[static.getAttr('LB'),np.zeros(4*cells)]
    typ=np.concatenate((static.getAttr('VType'),np.full(cells,'B'),np.full(cells,'C'),np.full(cells,'B'),np.full(cells,'C')))
    x=m.addMVar(columns,lb=lb,ub=ub,vtype=typ)
    obj=np.r_[static.getAttr('Obj'),np.zeros(cells),rates[ci,:].ravel(),np.zeros(cells*2)]
    m.setObjective(obj@x+static.ObjCon,gp.GRB.MINIMIZE)
    A=static.getA()
    m.addMConstr(sparse.hstack([A,sparse.csr_matrix((A.shape[0],4*cells))],format='csr'),x,np.array(static.getAttr('Sense')),np.array(static.getAttr('RHS')))
    cp=np.arange(P,dtype=np.int32);z=np.arange(cells,dtype=np.int32);pair=z//S;slot=z%S
    yc=np.array([vi[f'Y[{T[i]},{C[j]}]'] for i,j in zip(ti,ci)]);tc=np.array([vi[f'tau[{T[i]},{C[j]}]'] for i,j in zip(ti,ci)])
    gt=np.array([vi[f'G[{T[i]},1,{C[j]}]'] for i,j in zip(ti,ci)])
    ac=np.array([vi[f'A[{c}]'] for c in C]);M=d['M']
    def block(n,terms,sense,rhs):
        rows=[];cols=[];vals=[]
        for r,c,v in terms:
            rows.append(r);cols.append(c);vals.append(np.broadcast_to(v,len(r)))
        mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(n,columns)).tocsr()
        m.addMConstr(mat,x,sense,np.broadcast_to(rhs,n).copy())
    block(P,[(pair,g0+z,1),(cp,gt,-1)],'=',0)
    block(P,[(pair,w0+z,1),(cp,yc,-1)],'=',0)
    block(len(T),[(ti,yc,1)],'<',1)
    block(P,[(pair,w0+z,q[slot]),(cp,tc,-1),(cp,yc,-base)],'<',0)
    block(P,[(pair,w0+z,-end[slot]),(cp,tc,1),(cp,yc,base)],'<',0)
    block(cells,[(z,g0+z,1),(z,w0+z,-d['D_max'])],'<',0)
    later=slot>0
    block(cells,[(z,h0+z,1),(z,w0+z,-1),(z[later],h0+z[later]-1,-1)],'=',0)
    block(cells,[(z,v0+z,1),(z,h0+z,-1)],'<',0)
    slot_station=ci[pair]*S+slot;sn=np.arange(len(C)*S)
    block(len(C)*S,[(slot_station,v0+z,1),(sn,ac[sn//S],-1)],'<',0)
    # A bus type's total incoming X is its original selected-type quantity.
    # Add one exact continuous representative per (trip,type) by reusing its
    # original unique sum through a matrix linking separately appended variables.
    y=m.addMVar((len(T),len(K)),lb=0,ub=1)
    for i,trip in enumerate(T):
        for k,v in enumerate(K):
            ids=[vi[f'X[{p},{trip},{v}]'] for p in d['Tprime_i'][trip]]
            m.addConstr(y[i,k]==x[ids].sum())
    # These vectorized rows replace every (start slot, later slot) pair. The unique
    # charging start implies that all positive energy belongs to that single slot.
    for k,v in enumerate(K):
        terms=[(z,tc[pair],1),(z,yc[pair],base[pair]),(z,gt[pair],1/d['sigma'][v]),(z,v0+z,-M),(z,h0+z,M)]
        rr=np.concatenate([r for r,c,w in terms]);cc=np.concatenate([c for r,c,w in terms]);vv=np.concatenate([np.broadcast_to(w,len(r)) for r,c,w in terms])
        A=sparse.coo_matrix((vv,(rr,cc)),shape=(cells,columns)).tocsr()
        active=sparse.coo_matrix((np.full(cells,M),(z,ti[pair])),shape=(cells,len(T))).tocsr()
        m.addConstr(A@x+active@y[:,k]<=q[slot]+2*M)
    x.Start=warm
    y.Start=np.array([[sum(src[f'X[{p},{i},{k}]'] for p in d['Tprime_i'][i]) for k in K] for i in T])
    m.update();m.Params.TimeLimit=max(.01,time_limit-(time.monotonic()-start)-min(45,time_limit*.025));m.Params.IntFeasTol=1e-8;m.Params.FeasibilityTol=1e-7
    m.optimize()
    if not m.SolCount:raise ValueError('Full fleet/charger optimization did not retain its validated incumbent')
    point=x.X;fineW=np.rint(point[w0:g0]).reshape(shape);fineG=point[g0:v0].reshape(shape);fineV=np.rint(point[v0:h0]).reshape(shape)
    values={n:float(v) for n,v in zip(names,point[:w0]) if not n.startswith('G[')}
    audited=source_residuals(d,values,(fineG,fineW,fineV),static)
    if not audited['passed'] or abs(audited['objective_recomputed']-m.ObjVal)>1.e-4:raise ValueError(audited)
    for label,field in [('W',fineW),('G',fineG),('V',fineV)]:
        for a,i in enumerate(T):
            for b,c in enumerate(C):
                for z,n in enumerate(N):values[f'{label}[{i},{n},{c}]']=float(field[a,b,z]) if label=='G' else int(field[a,b,z])
    dims=dict(variables=int(m.NumVars),constraints=int(m.NumConstrs))
    # The source emits row 20 only for starts after the trip reaches the
    # charging site, and only for later (or identical) occupancy periods.
    count20=int(np.sum((end[None,:]>=base[:,None])*(S-np.arange(S))[None,:]))*len(K)
    source_rows=static.NumConstrs+3*P+len(T)*S+len(T)+cells+len(C)*S+count20
    out=dict(status='optimal' if m.Status==gp.GRB.OPTIMAL else 'feasible_not_proven_optimal',objective_value=float(m.ObjVal),
             bound=float(m.ObjBound),native_status=int(m.Status),native_seconds=float(m.Runtime),validation=audited,
             decision_values=values,solver_metadata={'actual_counts':dims,'original_variables':len(values),'source_model':{'variables':len(values),'constraints':int(source_rows)},'cumulative_and_type_auxiliaries':dims['variables']-len(values)})
    m.dispose();static.dispose()
    return out


def check_submission(data,candidate,core,ctx):
    try:
        d=data['model_data'];trips=d['T'];C=d['C'];N=d['N'];static=static_model(data,core)
        fields=[v.VarName for v in static.getVars() if not v.VarName.startswith('G[')]
        key=next((k for k in ('decision_values','variables','variable_values') if k in candidate),'decision_values')
        coords=candidate[key]
        if ctx and (not isinstance(coords,dict) or ctx.get('name_map',{}).get('variables') or any(f not in coords for f in fields[:10])):
            from field_alignment import align_variable_values
            order=[*fields,*(f'{tag}[{i},{n},{c}]' for tag in ['W','G','V'] for i in trips for c in C for n in N)]
            coords=align_variable_values(ctx,order,coords,key)
            if not isinstance(coords,dict):coords=dict(zip(order,coords,strict=True))
        if not isinstance(coords,dict) or len(coords)!=len(fields)+3*len(trips)*len(C)*len(N):raise ValueError('Unexpected original decision count')
        def val(key):
            v=coords[key]
            if type(v) not in (float,int) or not math.isfinite(v):raise ValueError('Invalid scalar decision '+key)
            return v
        normal={field:val(field) for field in fields}
        arr=[np.fromiter((val(f'{tag}[{i},{n},{c}]') for i in trips for c in C for n in N),dtype=float).reshape(len(trips),len(C),len(N)) for tag in ['G','W','V']]
        result=source_residuals(d,normal,arr,static);static.dispose()
        for key in ('objective','objective_value'):
            if key in candidate:
                v=float(candidate[key])
                if not math.isfinite(v) or abs(v-result['objective_recomputed'])>1.e-4:
                    raise ValueError('Submitted objective does not match the original source costs')
        if ctx and ctx.get('export_values'):ctx['exported_values']=coords
        return result
    except (KeyError,TypeError,ValueError,OverflowError,IndexError) as exc:
        return dict(passed=False,violation=str(exc))

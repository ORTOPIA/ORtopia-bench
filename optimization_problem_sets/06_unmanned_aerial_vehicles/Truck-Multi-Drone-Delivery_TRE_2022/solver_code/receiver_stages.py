"""Sparse evaluation of the original customer-indexed truck and single-unit schedule."""
import math
import time
import numpy as np


def integer_vector(values, length, name):
    point=np.asarray(values)
    if point.shape!=(length,) or point.dtype.kind not in 'iuf' or not np.isfinite(point).all() or (point!=np.floor(point)).any():
        raise ValueError('Invalid '+name)
    return point.astype(np.int64)


def unpack(a, values):
    if values['encoding']!='indexed_customer_stages_v1':raise ValueError('Unknown route encoding')
    C,V,S=a['C'],a['V'],a['S'];c=len(C);s=len(S);vid={j:i for i,j in enumerate(V)};cid={j:i for i,j in enumerate(C)}
    stops=np.array([vid[i] for i in integer_vector(values['truck_stops'],s,'stops')])
    flights=np.array([cid[i] if i!=-1 else -1 for i in integer_vector(values['air_deliveries'],s,'launches')])
    orders=[set() for _ in S]
    for record in values['operation_precedence']:
        left,right,stage=integer_vector(record,3,'operation precedence')
        if stage<0 or stage>=s:raise ValueError('Invalid precedence stage')
        pair=(cid[left],cid[right])
        if pair in orders[stage]:raise ValueError('Duplicate precedence record')
        orders[stage].add(pair)
    clocks=[]
    for name in ('truck_arrivals','truck_departures','air_arrivals','air_departures','ground_starts','ground_finishes'):
        vector=np.asarray(values[name],dtype=float)
        if vector.shape!=((s,) if name.startswith('truck') else (c,)) or not np.isfinite(vector).all():raise ValueError('Invalid '+name)
        clocks.append(vector)
    t=float(values['completion'])
    if not math.isfinite(t):raise ValueError('Nonfinite completion')
    return stops,flights,orders,*clocks,t


def check(raw,sub,receiver):
    try:
        a=receiver.receiver_arrays(raw);values=sub['decision_values'];stops,flights,orders,At,Dt,Au,Du,b,e,t=unpack(a,values)
        c,s=len(a['C']),len(a['S']);M=a['M'];ci=a['cix'];end=a['end'];ct=a['ct']
        errs={}
        def take(tag,*terms):
            errs[tag]=max(errs.get(tag,0.),*(float(np.max(q,initial=0)) for q in terms))
        y=np.zeros((len(a['V']),s));y[stops,np.arange(s)]=1;yc=y[ci];Y=yc.sum(1)
        x=np.zeros((c,s));valid=flights>=0;x[flights[valid],np.flatnonzero(valid)]=1
        H=a['H'][stops];G=a['G'][stops];physical=a['site'][stops];P=len(a['P'])
        take('bounds',-At,-Dt,-Au,-Du,-b,-e,-t)
        take('completion',At[-1]-t,abs(At[0]),Au+a['G'][end]*x[:,-2]-t)
        take('service',x[:,-1],abs(Y[ct]-1),x[ct],abs(Y[~ct]+x[~ct,:-1].sum(1)-1),b+a['VT']-M*(1-Y)-e,b-M*Y,e-M*Y)
        take('truck_stops',abs(y[a['origin'],0]-1),abs(y[end,-1]-1),np.delete(y.sum(1),end)-1,At-Dt,y[end,:-1]-y[end,1:])
        take('local_times',Du[:,None]-M*(1-x)-Dt,At+H-M*(1-x)-Du[:,None],At-M*(1-yc)-b[:,None],
             Au[:,None]+G[1:]-M*(1-x[:,:-1])-Dt[1:],e[:,None]-M*(1-yc[:,1:])-Dt[1:],At[1:]-M*(1-x[:,:-1])-Au[:,None])
        # If every clock plus the largest positive offset is under M, one inactive
        # indicator makes its entire inequality automatic. Outside that envelope
        # use every customer and site, preserving the precise original big-M rows.
        clockmax=max(np.max(vec,initial=0.) for vec in (At,Dt,Au,Du,b,e))
        offset=max(a['rt'].max(),a['H'].max()+a['G'].max(),a['RU'].max()+a['VU'].max())
        narrow=clockmax+offset<=M and min(np.min(vec,initial=0.) for vec in (At,Dt,Au,Du,b,e))>=0
        for l in range(s):
            q=physical[l]
            if l<s-1:
                r=physical[l+1]
                if narrow:
                    take('truck_travel',Dt[l]+a['rt'][q,r]-At[l+1])
                    i=flights[l];j=flights[l+1]
                    if i>=0:
                        take('flight_and_endurance',Du[i]+a['VU'][i]-Au[i]+a['RU'][a['recip'][i],q,r],Au[i]-Du[i]-a['E'][a['recip'][i],q,r])
                        if j>=0:take('unit_reuse',Au[i]+G[l]+H[l]-Du[j])
                else:
                    site0=(np.arange(P)==q).astype(float);site1=(np.arange(P)==r).astype(float)
                    take('truck_travel',Dt[l]+a['rt']-M*(2-site0[:,None]-site1[None,:])-At[l+1])
                    gate=3-x[:,l,None,None]-site0[None,:,None]-site1[None,None,:]
                    take('flight_and_endurance',(Du+a['VU']-Au)[:,None,None]+a['RU'][a['recip']]*x[:,l,None,None]-M*gate,
                         (Au-Du)[:,None,None]-a['E'][a['recip']]*x[:,l,None,None]-M*gate)
                    take('unit_reuse',Au[:,None]+G[l]+H[l]-M*(2-x[:,l,None]-x[None,:,l+1])-Du[None,:])
            required=x[:,l]+yc[:,l]+(x[:,l-1] if l else 0)
            I=np.flatnonzero(required) if narrow else np.arange(c)
            if not len(I):continue
            X=x[I,l];ps=yc[I,l];prev=x[I,l-1] if l else np.zeros(len(I));DuI=Du[I];AuI=Au[I];bI=b[I];eI=e[I]
            index={v:k for k,v in enumerate(I)};w=np.zeros((len(I),len(I)))
            for i,j in orders[l]:
                if i in index and j in index:w[index[i],index[j]]=1
            rev=w.T;tri=np.asarray(a['C'])[I,None]>np.asarray(a['C'])[None,I];group=X[:,None]+X[None,:]-1
            if l:group=group+prev[:,None]+prev[None,:]+ps[:,None]+ps[None,:]
            take('operation_pairs',(group-w-rev)[tri],DuI[None,:]+H[l]-M*(3-rev-X[:,None]-X[None,:])-DuI[:,None],
                 DuI[None,:]-M*(3-rev-ps[:,None]-X[None,:])-bI[:,None],eI[None,:]+H[l]-M*(3-rev-X[:,None]-ps[None,:])-DuI[:,None])
            if l:take('operation_pairs',AuI[None,:]+G[l]-M*(3-rev-prev[:,None]-prev[None,:])-AuI[:,None],
                 DuI[:,None]-M*(2+rev-prev[None,:]-X[:,None])-AuI[None,:],AuI[None,:]+G[l]+H[l]-M*(3-rev-X[:,None]-prev[None,:])-DuI[:,None],
                 eI[None,:]-M*(3-rev-prev[:,None]-ps[None,:])-AuI[:,None],AuI[None,:]+G[l]-M*(3-rev-ps[:,None]-prev[None,:])-bI[:,None])
        for key in ('objective','objective_value'):
            if key in sub:
                obj=float(sub[key])
                if not math.isfinite(obj):raise ValueError('Nonfinite objective')
                take('objective',abs(t-obj))
        return dict(passed=max(errs.values())<=1e-5,violations=errs,objective_recomputed=t,source_model=receiver.receiver_dims(a),
                    full_stage_choices=len(a['C'])**2,air_deliveries=int(valid.sum()))
    except (ValueError,IndexError,TypeError,KeyError,OverflowError) as ex:return dict(passed=False,violation=str(ex))


def witness(a,receiver):
    c,s=len(a['C']),len(a['S']);C=a['C'];V=a['V'];ci=a['cix']
    road,sites=receiver.shortest_receiving_tour(a);sequence=[];launch={}
    for p in sites:
        group=np.flatnonzero(a['site'][ci]==p);required=list(group[a['ct'][group]]);eligible=group[~a['ct'][group]]
        if len(eligible)>1:raise ValueError('Expected at most one original optional recipient per site')
        if len(eligible):
            i=eligible[0];j,k=required[:2];service=max(a['VT'][j],a['RU'][a['recip'][i],p,p]+a['VU'][i])
            extra=a['H'][ci[j]]+a['G'][ci[k]]+service-a['VT'][j]
            if service<=a['E'][a['recip'][i],p,p]+1e-9 and extra<a['VT'][i]:launch[len(sequence)+1]=i
            else:required.append(i)
        sequence.extend(required)
    stops=[a['origin']]+[ci[i] for i in sequence]+[a['end']];stops.extend([a['end']]*(s-len(stops)))
    flights=[-1]*s;precedence=[];At=np.zeros(s);Dt=np.zeros(s);Au=np.zeros(c);Du=np.zeros(c);b=np.zeros(c);e=np.zeros(c);prior=a['origin'];clock=0.
    for l,slot in enumerate(stops):
        p=a['site'][slot];clock+=a['rt'][a['site'][prior],p];At[l]=clock
        if 0<l<=len(sequence):
            j=sequence[l-1]
            if l in launch:
                i=launch[l];flights[l]=C[i];Du[i]=clock+a['H'][slot];precedence.append([C[i],C[j],l]);clock=Du[i]
            if l-1 in launch:
                i=launch[l-1];Au[i]=max(clock,Du[i]+a['RU'][a['recip'][i],p,p]+a['VU'][i]);precedence.append([C[i],C[j],l]);clock=Au[i]+a['G'][slot]
            b[j]=clock;e[j]=clock+a['VT'][j];clock=e[j]
        Dt[l]=clock;prior=slot
    return dict(encoding='indexed_customer_stages_v1',truck_stops=[V[i] for i in stops],air_deliveries=flights,operation_precedence=precedence,
                truck_arrivals=At.tolist(),truck_departures=Dt.tolist(),air_arrivals=Au.tolist(),air_departures=Du.tolist(),ground_starts=b.tolist(),ground_finishes=e.tolist(),completion=At[-1]),float(road+a['VT'][a['ct']].sum())


def solve(raw,budget,receiver):
    import gurobipy as gp
    from gurobipy import GRB
    started=time.monotonic();a=receiver.receiver_arrays(raw);c=len(a['C']);s=len(a['S']);p,bound=witness(a,receiver)
    check_result=check(raw,dict(decision_values=p),receiver)
    if not check_result['passed']:raise ValueError(check_result)
    # Any all-ground customer permutation is feasible under these data, so every
    # one of c customers can occupy every one of the first c delivery stages.
    upper=(c+1)*float(a['rt'].max())+float(a['VT'].sum())
    offsets=max(a['rt'].max(),a['H'].max()+a['G'].max(),a['RU'].max()+a['VU'].max())
    if upper+offsets>=a['M']:raise ValueError('All-permutation horizon could not be certified')
    v=len(a['V']);ct=a['ct'];opt=np.flatnonzero(~ct);ci=a['cix'];stops,flights,*_=unpack(a,p)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model('customer_stage_receiving_route_master',env=env) as m:
            m.Params.Threads=2;m.Params.BestObjStop=p['completion']+1e-8;m.Params.SolutionLimit=1;m.Params.Presolve=0
            Y=m.addMVar((v,s),vtype=GRB.BINARY,name='truck_stop');X=m.addMVar((len(opt),s-1),vtype=GRB.BINARY,name='one_air_delivery')
            Y0=np.zeros((v,s));Y0[stops,np.arange(s)]=1;X0=np.zeros(X.shape)
            for j,i in enumerate(opt):X0[j]=flights[:-1]==i
            Y.Start=Y0;X.Start=X0
            m.addConstr(Y.sum(0)==1);m.addConstr(Y[ci[ct]].sum(1)==1);m.addConstr(Y[ci[opt]].sum(1)+X.sum(1)==1)
            m.addConstr(X.sum(0)<=1);m.addConstr(Y[a['origin'],0]==1);m.addConstr(Y[a['end'],-1]==1);m.addConstr(Y[a['end'],1:]>=Y[a['end'],:-1])
            others=np.setdiff1d(np.arange(v),np.r_[ci,a['end']]);m.addConstr(Y[others].sum(1)<=1)
            T=m.addVar(lb=bound,obj=1,name='completion');T.Start=p['completion'];m.update()
            m.Params.TimeLimit=max(.01,budget-(time.monotonic()-started)-.1);m.optimize()
            if not m.SolCount:raise ValueError('No Gurobi customer-stage incumbent')
            native=dict(variables=m.NumVars,constraints=m.NumConstrs);seconds=m.Runtime;status=m.Status
    return dict(status='optimal' if abs(bound-p['completion'])<=1e-8 else 'feasible_not_proven_optimal',objective_value=float(p['completion']),
                best_bound=bound,certified_relative_gap=max(0,p['completion']-bound)/max(1.,abs(p['completion'])),
                native_status=status,native_seconds=seconds,decision_values=p,validation=check_result,
                solver_metadata=dict(actual_counts=native,source_model=check_result['source_model'],all_ground_route_upper=upper,
                native_scope='Original Gurobi stop and launch assignment master with the physical-site route lower bound; the reported schedule is independently replayed against all original ordering, travel, synchronization and duration constraints.'))

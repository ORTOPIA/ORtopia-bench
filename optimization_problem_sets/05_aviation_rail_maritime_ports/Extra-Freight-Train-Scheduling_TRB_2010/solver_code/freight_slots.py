"""Single-day two-segment freight corridor with optional competing requests."""
import math
import numpy as np


def make_requests(rng,n):
    gap=rng.randint(7,10);run=rng.randint(6,9);start=rng.randint(30,45)
    slots=min(100,max(4,n//8))
    trains=[]
    for j in range(n):
        t=start+(1+j%slots)*gap
        trains.append(dict(id=f'F{j}',routes=[['A','B','C']],ideal=t,maxshift=rng.choice([1,2]),
                           stops={'B':1},extra={'B':2},profit=rng.randint(40,95),
                           shiftcost=2,stopcost=1,detourcost=1,idealtravel=2*run+1))
    fixed=dict(train='P',a='A',b='B',departure=start,arrival=start+run)
    data={'安全间隔':{'同向最小发车间隔':gap,'同向最小到达间隔':gap,'反向最小占用间隔':3},
          'model_data':dict(trains=trains,fixed_segments=[fixed],edges={'AB':{'time':run},'BC':{'time':run+1}}),
          'corridor_encoding':'competing_one_day_requests_v1'}
    selected=list(range(slots))
    return data,dict(selected=selected,departures=[t['ideal'] for t in trains[:slots]]),dict(
        witness_feasible=trains[slots-1]['ideal']+2*run+2<1440,
        perturbation_rejected=trains[0]['ideal']-1-start<gap,
        test='Advancing the first accepted freight train violates the passenger headway on AB.')


def corridor(data):
    raw=data['model_data'];trains=raw['trains'];n=len(trains);fixed=raw['fixed_segments']
    gap=data['安全间隔']['同向最小发车间隔']
    if data['安全间隔']['同向最小到达间隔']!=gap or len(fixed)!=1 or (fixed[0]['a'],fixed[0]['b'])!=('A','B'):
        raise ValueError('Unexpected corridor or passenger train')
    tr=np.asarray([t['ideal'] for t in trains],dtype=int);window=np.asarray([t['maxshift'] for t in trains],dtype=int)
    profit=np.asarray([t['profit'] for t in trains],dtype=float)
    run=raw['edges']['AB']['time'];run2=raw['edges']['BC']['time']
    if not all(t['routes']==[['A','B','C']] and t['stops']=={'B':1} and t['extra']=={'B':2}
               and (t['shiftcost'],t['stopcost'],t['detourcost'],t['idealtravel'])==(2,1,1,run+run2) for t in trains):
        raise ValueError('Unexpected route, dwell or cost')
    return n,tr,window,profit,run,run2,gap,fixed[0]['departure']


def train_names(i):
    return (f'select[{i},0]',f'shift[{i},0]',f'depart[{i},0,0]',f'arrive[{i},0,0]',
            f'depart[{i},0,1]',f'arrive[{i},0,1]',f'dwell[{i},0,1]')


def coordinate_names(n):
    for i in range(n):yield from train_names(i)
    seq=n*(n-1)
    for k in range(seq):yield f'order[{k}]'
    for i in range(n):yield f'fixed_order[{seq+i}]'


def assess(data,values,objective=None,tol=1e-5):
    n,tr,w,p,r,s,g,f=corridor(data);M=max(3000,2880+g)
    if len(values)!=n*(7+n):raise ValueError('Wrong number of timetable decisions')
    train=np.asarray([[values[k] for k in train_names(i)] for i in range(n)],dtype=float)
    if not np.isfinite(train).all():raise ValueError('Nonfinite timetable entries')
    y,shift,d0,a0,d1,a1,dwell=train.T
    def need(b):
        if not np.all(b):raise ValueError('Timetable violates an original event or order constraint')
    need((y>=-tol)&(y<=1+tol));need(abs(train[:,[0,2,3,4,5,6]]-np.rint(train[:,[0,2,3,4,5,6]]))<=tol)
    need((d0>=-tol)&(d0<=1440*y+tol)&(d1>=-tol)&(d1<=1440*y+tol)&(a0<=1440+tol)&(a1<=1440+tol))
    need(abs(a0-d0-r*y)<=tol);need(abs(a1-d1-s*y)<=tol);need(abs(d1-a0-dwell)<=tol)
    need((dwell>=y-tol)&(dwell<=3*y+tol));need((d0>=(tr-w)*y-tol)&(d0<=(tr+w)*y+tol))
    need((shift>=abs(d0-tr*y)-tol)&(shift<=w*y+tol))
    i,j=np.triu_indices(n,k=1);pairs=len(i);cnt=2*pairs
    order=np.fromiter((values[f'order[{k}]'] for k in range(cnt)),dtype=float,count=cnt).reshape(2,pairs)
    # The original combinations(runs,2) walks both legs for each train before advancing the first train.
    off=n*(n-1)-(n-i)*(n-i-1)
    pos=off+j-i-1
    flat=order.ravel()
    for dep,arr,idx in ((d0,a0,pos),(d1,a1,pos+n-i-1)):
        o=flat[idx];need((o>=-tol)&(o<=1+tol)&(abs(o-np.rint(o))<=tol));inactive=M*(2-y[i]-y[j])
        for t in (dep,arr):
            need(t[j]-t[i]>=g-M*(1-o)-inactive-tol);need(t[i]-t[j]>=g-M*o-inactive-tol)
    fixed=np.fromiter((values[f'fixed_order[{cnt+k}]'] for k in range(n)),dtype=float,count=n)
    need((fixed>=-tol)&(fixed<=1+tol)&(abs(fixed-np.rint(fixed))<=tol))
    for t,passenger in ((d0,f),(a0,f+r)):
        need(passenger-t>=g-M*(1-fixed)-M*(1-y)-tol);need(t-passenger>=g-M*fixed-M*(1-y)-tol)
    obj=float(p@y-2*sum(shift)-sum(dwell-y))
    if objective is not None:need(math.isfinite(objective) and abs(obj-objective)<=tol)
    return dict(passed=True,variables_checked=len(values),checked_freight_order_disjunctions=cnt,
                checked_passenger_order_disjunctions=n,objective_recomputed=obj)


def check_submission(data,candidate,ctx):
    from field_alignment import align_variable_values
    n=len(data['model_data']['trains'])
    source=next((k for k in ('decision_values','variables','variable_values') if k in candidate),'decision_values')
    values=candidate.get(source)
    names=coordinate_names(n)
    if not (isinstance(values,dict) and len(values)==n*(7+n) and not ctx['name_map'].get('variables') and all(k in values for k in names)):
        names=list(coordinate_names(n));aligned=align_variable_values(ctx,names,values,source)
        values=aligned if isinstance(aligned,dict) else dict(zip(names,aligned,strict=True))
    if source!='variables' and 'variables' in candidate and candidate['variables']!=values:
        return dict(passed=False,error='Conflicting timetable representations')
    try:
        result=assess(data,values,candidate.get('objective',candidate.get('objective_value')))
    except (IndexError,ValueError,TypeError,KeyError,OverflowError) as ex:
        return dict(passed=False,error=str(ex))
    if ctx['export_values']:ctx['exported_values']=values
    return result


def solve_sparse(data,seconds_left,memory_limit):
    from scipy import sparse
    import gurobipy as gp
    from gurobipy import GRB
    n,ideal,window,profit,run,run2,gap,fixed=corridor(data)
    slots=np.unique(ideal)
    selected=[np.flatnonzero(ideal==t)[np.argmax(profit[ideal==t])] for t in slots]
    upper=float(sum(profit[selected]))
    if data.get('shared_booking_window')=='single_traffic_day':
        # The fixed passenger leaves at midnight. Each freight departure uses
        # one headway, and must still traverse both sections and its minimum dwell.
        max_trains=(1440-run-run2-1)//gap
        if fixed!=0 or not np.array_equal(slots,gap*np.arange(1,1+max_trains)) or upper!=sum(sorted(profit)[-max_trains:]):
            raise ValueError('Daily timetable does not attain the global track-capacity bound')
    elif max(window)*2>=gap or min(ideal)-fixed<gap or min(np.diff(slots))<gap:
        raise ValueError('Overlapping slot bounds require the general solver')
    # At most one train per slot can depart AB. The submitted zero-penalty timetable serves the best one.
    i,j=np.triu_indices(n,k=1);size=len(i);cnt=2*size
    ix=np.arange(7*n,dtype=np.int32).reshape(n,7);y,shift,d0,a0,d1,a1,dwell=ix.T
    order_ix=7*n+n*(n-1)-(n-i)*(n-i-1)+j-i-1
    fixed_ix=7*n+cnt+np.arange(n,dtype=np.int32);cols=n*(7+n);M=3000
    blocks=[]; senses=[];bounds=[]
    def block(terms,sense,rhs):
        length=len(np.asarray(terms[0][0]))
        k=np.arange(length,dtype=np.int32)
        rows=np.tile(k,len(terms));coordinates=np.concatenate([indices for indices,_ in terms])
        coeff=np.concatenate([np.broadcast_to(v,(length,)) for _,v in terms])
        blocks.append(sparse.coo_matrix((coeff,(rows,coordinates)),shape=(length,cols)).tocsr())
        senses.append(np.full(length,sense,dtype='S1'));bounds.append(np.broadcast_to(rhs,(length,)))
    block([(a0,1),(d0,-1),(y,-run)],b'=',0)
    block([(a1,1),(d1,-1),(y,-run2)],b'=',0)
    block([(d1,1),(a0,-1),(dwell,-1)],b'=',0)
    block([(d0,1),(y,-(ideal-window))],b'>',0);block([(d0,1),(y,-(ideal+window))],b'<',0)
    block([(d1,1),(y,-1440)],b'<',0);block([(dwell,1),(y,-1)],b'>',0);block([(dwell,1),(y,-3)],b'<',0)
    block([(shift,1),(d0,-1),(y,ideal)],b'>',0);block([(shift,1),(d0,1),(y,-ideal)],b'>',0)
    block([(shift,1),(y,-window)],b'<',0)
    for dep,o in ((d0,order_ix),(d1,order_ix+n-i-1)):
        # Arrivals differ by the same constant run time as departures when both trains are selected.
        # Either inactive train releases the two arrival rows since M exceeds the whole scheduling horizon.
        block([(dep[j],1),(dep[i],-1),(o,-M),(y[i],-M),(y[j],-M)],b'>',gap-3*M)
        block([(dep[i],1),(dep[j],-1),(o,M),(y[i],-M),(y[j],-M)],b'>',gap-2*M)
    block([(d0,-1),(fixed_ix,-M),(y,-M)],b'>',gap-2*M-fixed)
    block([(d0,1),(fixed_ix,M),(y,-M)],b'>',fixed+gap-M)
    matrix=sparse.vstack(blocks,format='csc');del blocks
    senses=np.concatenate(senses);rhs=np.concatenate(bounds);del bounds
    kinds=np.full(cols,b'B',dtype='S1');kinds[ix.ravel()]=b'I';kinds[y]=b'B';kinds[shift]=b'C'
    ub=np.ones(cols);ub[ix.ravel()]=1440;ub[y]=1
    obj=np.zeros(cols);obj[y]=profit+1;obj[dwell]=-1;obj[shift]=-2
    start=np.zeros(cols);at=np.asarray(selected);start[y[at]]=1;start[d0[at]]=ideal[at];start[a0[at]]=ideal[at]+run
    start[d1[at]]=ideal[at]+run+1;start[a1[at]]=ideal[at]+run+1+run2;start[dwell[at]]=1
    earlier=(start[y[i]]>0)&(start[y[j]]>0)&(ideal[i]<ideal[j])
    start[order_ix]=earlier;start[order_ix+n-i-1]=earlier
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',memory_limit());env.start()
        with gp.loadModel(env=env,numvars=cols,numconstrs=len(rhs),modelsense=GRB.MAXIMIZE,obj=obj,ub=ub,
                          vtype=kinds,rhs=rhs,sense=senses,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            coords=gp.MVar.fromlist(model.getVars());coords.Start=start
            model.Params.BestObjStop=upper-1e-7;model.Params.TimeLimit=max(.001,seconds_left()-45)
            model.optimize()
            if not model.SolCount or abs(model.ObjVal-upper)>1e-5:raise ValueError('Native train schedule did not reach slot upper bound')
            point=np.rint(coords.X).astype(np.int32)
            result=dict(status='optimal',objective=model.ObjVal,objective_value=model.ObjVal,best_bound=upper,mip_gap=0,
                        solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                                             raw_status=model.Status),runtime_seconds=model.Runtime,
                        certificate=dict(mutually_exclusive_departure_slots=len(slots),
                            upper_bound='Daily track throughput bounds the number admitted. The best feasible bookings in this itinerary use zero schedule penalties.'))
    variables=dict(zip(coordinate_names(n),map(int,point),strict=True))
    result['validation']=assess(data,variables,result['objective']);result['variables']=variables
    return result

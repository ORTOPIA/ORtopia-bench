import math
import time
import numpy as np


def add_receivers(raw,total,seed):
    d=raw['model_data'];orig=list(d['C']);V=list(d['V']);rng=np.random.default_rng(seed)
    if total<len(orig)*4 or len(d['U'])!=1:raise ValueError('The receiving-site profile needs at least four recipients per original customer address and one delivery unit')
    added=list(range(max(V)+1,max(V)+1+total-len(orig)));where={v:v for v in V};old=list(orig)
    for k,i in enumerate(added):
        src=orig[k%len(orig)];where[i]=src;d['V'].append(i);d['C'].append(i);d['C_T'].append(i)
        xy=list(raw['completed_coordinates'][str(src)]);raw['completed_coordinates'][str(i)]=xy;raw['customers'].append({'id':i,'x':xy[0],'y':xy[1]})
        d['VT'][str(i)]=float(d['VT'][str(src)]*rng.uniform(.65,1.55));d['VU'][str(i)]=d['VU'][str(src)]
        for key in ('G','H'):d[key][str(i)]=d[key][str(src)]
    d['S']=list(range(len(d['V'])))
    raw['receiver_sites']={'encoding':'commercial_address_customers_v1','original_customers':old,'physical_nodes':V,'site_of':{str(k):v for k,v in where.items()},
                           'travel_table_rule':'RT, RU and E of each customer are looked up at its mapped original address. All recipient IDs retain separate service, visit, and order variables.'}


def receiver_arrays(raw):
    d=raw['model_data'];layout=raw['receiver_sites'];P=layout['physical_nodes'];V=d['V'];C=d['C'];sc=d['S'];u,=d['U'];at={q:i for i,q in enumerate(P)};site=np.array([at[layout['site_of'][str(i)]] for i in V]);cix=np.array([V.index(i) for i in C]);phys=site[cix]
    rt=np.array([[d['RT'][f'{a},{b}'] for b in P] for a in P]);orig=layout['original_customers'];get=lambda k,i:d[k][str(i)]
    RU=np.array([[[d['RU'][f'{a},{i},{b},{u}'] for b in P] for a in P] for i in orig]);E=np.array([[[d['E'][f'{a},{i},{b},{u}'] for b in P] for a in P] for i in orig])
    recip=np.array([orig.index(P[x]) for x in phys]);ct=np.array([i in d['C_T'] for i in C])
    return dict(V=V,C=C,P=P,S=sc,u=u,site=site,cix=cix,rt=rt,RU=RU,E=E,recip=recip,ct=ct,H=np.array([get('H',i) for i in V]),G=np.array([get('G',i) for i in V]),
        VT=np.array([get('VT',i) for i in C]),VU=np.array([get('VU',i) for i in C]),M=d['M'],origin=V.index(0),end=V.index(d['end']))


def receiver_dims(a):
    v,c,s,u=len(a['V']),len(a['C']),len(a['S']),1;ct=np.sum(a['ct']);pairs=c*(c-1)//2
    count=v*s+c*u*s+c*c*s+2*s+4*c+1
    rows=2+c*(1+u+1+3)+int(ct)*u*s+2+v-1
    rows+=s*2+(s-1)*(1+v*v)+s*u+s*3*c+(s-1)*2*c+(s-1)*c*(1+c*u+2*v*v)
    rows+=s*(pairs+3*c*c)+(s-1)*5*c*c
    return {'variables':count,'constraints':rows}


def receiver_names(a):
    for v in a['V']:
        for s in a['S']:yield f'y[{v},{s}]'
    for i in a['C']:
        for s in a['S']:yield f"x[{i},{a['u']},{s}]"
    for i in a['C']:
        for j in a['C']:
            for s in a['S']:yield f'w[{i},{j},{s}]'
    for tag,family in [('aT',a['S']),('dT',a['S']),('aU',a['C']),('dU',a['C']),('b',a['C']),('e',a['C'])]:
        for idx in family:yield f'{tag}[{idx}]'
    yield 'completion'


def unpack_receiver(a,z):
    v,c,s=len(a['V']),len(a['C']),len(a['S']);lengths=[v*s,c*s,c*c*s,s,s,c,c,c,c,1]
    p=np.split(z,np.cumsum(lengths)[:-1]);return p[0].reshape(v,s),p[1].reshape(c,s),p[2].reshape(c,c,s),*p[3:9],p[9][0]


def receiver_audit(a,z):
    if not np.isfinite(z).all():raise ValueError('Nonfinite receiver decision')
    y,x,w,At,Dt,Au,Du,b,e,t=unpack_receiver(a,z);v,c,s=len(a['V']),len(a['C']),len(a['S']);M=a['M'];ct=a['ct'];ci=a['cix'];end=a['end'];o=a['origin'];Y=y[ci].sum(axis=1);yc=y[ci];H=a['H']@y;G=a['G']@y;errs={}
    def take(tag,*values):
        errs[tag]=max(errs.get(tag,0.),*(float(np.max(v,initial=0)) for v in values))
    take('bounds',-z,np.maximum(y-1,0),np.maximum(w-1,0),np.maximum(x-1,0))
    take('integrality',abs(y-np.rint(y)),abs(x-np.rint(x)),abs(w-np.rint(w)))
    take('completion',At[-1]-t,abs(At[0]),Au+a['G'][end]*x[:,-2]-t)
    take('service',abs(x[:,-1]),abs(Y[ct]-1),abs(x[ct]),abs(Y[~ct]+x[~ct,:-1].sum(axis=1)-1),b+a['VT']-M*(1-Y)-e,b-M*Y,e-M*Y)
    take('truck_stops',abs(y[o,0]-1),abs(y[end,-1]-1),np.delete(y.sum(axis=1),end)-1,abs(y.sum(axis=0)-1),At-Dt,y[end,:-1]-y[end,1:],x.sum(axis=0)-1)
    site=a['site'];P=len(a['P']);physy=np.stack([y[site==j].max(axis=0) for j in range(P)])
    for l in range(s-1):take('truck_travel',Dt[l]+a['rt']-M*(2-physy[:,l,None]-physy[None,:,l+1])-At[l+1])
    take('local_times',Du[:,None]-M*(1-x)-Dt[None,:],At[None,:]+H[None,:]-M*(1-x)-Du[:,None],At[None,:]-M*(1-yc)-b[:,None],
         Au[:,None]+G[None,1:]-M*(1-x[:,:-1])-Dt[None,1:],e[:,None]-M*(1-yc[:,1:])-Dt[None,1:],At[None,1:]-M*(1-x[:,:-1])-Au[:,None])
    tri=np.array(a['C'])[:,None]>np.array(a['C'])[None,:]
    R=a['RU'][a['recip']];E=a['E'][a['recip']]
    for l in range(s):
        X=x[:,l];positions=yc[:,l];prev=x[:,l-1] if l else np.zeros(c);order=w[:,:,l].T
        group=X[:,None]+X[None,:]-1
        if l:group=group+prev[:,None]+prev[None,:]+positions[:,None]+positions[None,:]
        take('operation_pairs',(group-w[:,:,l]-order)[tri],Du[None,:]+H[l]-M*(3-order-X[:,None]-X[None,:])-Du[:,None],
             Du[None,:]-M*(3-order-positions[:,None]-X[None,:])-b[:,None],e[None,:]+H[l]-M*(3-order-X[:,None]-positions[None,:])-Du[:,None])
        if l:take('operation_pairs',Au[None,:]+G[l]-M*(3-order-prev[:,None]-prev[None,:])-Au[:,None],
             Du[:,None]-M*(2+order-prev[None,:]-X[:,None])-Au[None,:],
             Au[None,:]+G[l]+H[l]-M*(3-order-X[:,None]-prev[None,:])-Du[:,None],
             e[None,:]-M*(3-order-prev[:,None]-positions[None,:])-Au[:,None],
             Au[None,:]+G[l]-M*(3-order-positions[:,None]-prev[None,:])-b[:,None])
        if l<s-1:
            take('unit_reuse',Au[:,None]+G[l]+H[l]-M*(2-X[:,None]-x[None,:,l+1])-Du[None,:])
            gate=3-X[:,None,None]-physy[None,:,l,None]-physy[None,None,:,l+1]
            take('flight_and_endurance',(Du+a['VU']-Au)[:,None,None]+R*X[:,None,None]-M*gate,
                (Au-Du)[:,None,None]-E*X[:,None,None]-M*gate)
    return dict(passed=max(errs.values())<=1e-5,violations=errs,objective_recomputed=float(t),source_model=receiver_dims(a))


def shortest_receiving_tour(a):
    # The contracted truck route visits each customer address, including every
    # original address with a ground-only recipient. Optional staging sites
    # remain available as intermediate nodes through the shortest path metric.
    rt=a['rt'];metric=rt.copy();P=len(rt)
    for k in range(P):
        alt=metric[:,k,None]+metric[k,None,:];metric=np.minimum(metric,alt)
    sites=list(dict.fromkeys(a['site'][a['cix']].tolist()));start=a['site'][a['origin']];end=a['site'][a['end']]
    def dp(matrix):
        costs={(1<<j,j):(matrix[start,q],-1) for j,q in enumerate(sites)}
        for mask in range(1,1<<len(sites)):
            for j,q in enumerate(sites):
                if (mask,j) not in costs:continue
                for r,p in enumerate(sites):
                    if mask&(1<<r):continue
                    key=(mask|1<<r,r);val=costs[mask,j][0]+matrix[q,p]
                    if key not in costs or val<costs[key][0]:costs[key]=(val,j)
        full=(1<<len(sites))-1;value,last=min((costs[full,j][0]+matrix[q,end],j) for j,q in enumerate(sites));path=[]
        while last!=-1:
            path.append(sites[last]);prev=costs[full,last][1];full^=1<<last;last=prev
        return float(value),list(reversed(path))
    lower,_=dp(metric);_,visits=dp(rt);return lower,visits


def receiver_schedule(a):
    c=len(a['C']);s=len(a['S']);z=np.zeros(receiver_dims(a)['variables']);y,x,w,At,Dt,Au,Du,b,e,t=unpack_receiver(a,z)
    road,sites=shortest_receiving_tour(a);groups={p:[i for i,slot in enumerate(a['cix']) if a['site'][slot]==p] for p in sites}
    sequence=[];local={}
    for p in sites:
        ids=groups[p];required=[i for i in ids if a['ct'][i]];elective=[i for i in ids if not a['ct'][i]]
        if len(elective)>1:raise ValueError('This local delivery scheduler expects distinct original customer addresses')
        eligible=elective[0] if elective else None;air=False
        if eligible is not None and len(required)>=2:
            # Launch before the first ground service and recover before the
            # second. Test true source travel, endurance and both handling times.
            j,k=required[:2];H=a['H'][a['cix'][j]];G=a['G'][a['cix'][k]]
            duration=max(a['VT'][j],a['RU'][a['recip'][eligible],p,p]+a['VU'][eligible])
            extra=H+G+duration-a['VT'][j]
            if duration<=a['E'][a['recip'][eligible],p,p]+1e-9 and extra<a['VT'][eligible]:
                air=True;local[len(sequence)+1]=(eligible,j,k)
        sequence.extend(required+([] if air or eligible is None else [eligible]))
    positions=[a['origin']]+[a['cix'][j] for j in sequence]+[a['end']]
    positions.extend([a['end']]*(s-len(positions)));clock=0.;prior=a['origin'];incoming={}
    for stage,slot in enumerate(positions):
        clock+=a['rt'][a['site'][prior],a['site'][slot]];At[stage]=clock;y[slot,stage]=1
        if 0<stage<=len(sequence):
            j=sequence[stage-1]
            if stage in local:
                i,_,k=local[stage];x[i,stage]=1;Du[i]=clock+a['H'][slot];w[i,j,stage]=1;clock=Du[i]
                incoming[stage+1]=i
            if stage in incoming:
                i=incoming[stage];site=a['site'][slot];Au[i]=max(clock,Du[i]+a['RU'][a['recip'][i],site,site]+a['VU'][i]);w[i,j,stage]=1;clock=Au[i]+a['G'][slot]
            b[j]=clock;e[j]=clock+a['VT'][j];clock=e[j]
        Dt[stage]=clock;prior=slot
    z[-1]=At[-1];audit=receiver_audit(a,z)
    if not audit['passed']:raise ValueError(audit)
    return z,float(road+a['VT'][a['ct']].sum())

def solve_receivers(raw,budget=3600):
    if raw.get('receiving_grid')=='commercial_customer_stages_v1':
        import receiver_network,receiver_stages
        return receiver_stages.solve(raw,budget,receiver_network)
    import gurobipy as gp
    from gurobipy import GRB
    deadline=time.monotonic()+budget;a=receiver_arrays(raw);z,bound=receiver_schedule(a);y0,x0,w0,At0,Dt0,Au0,Du0,b0,e0,t0=unpack_receiver(a,z)
    n=len(a['C']);v=len(a['V']);s=len(a['S']);P=len(a['P']);m=gp.Model('coupled_customer_receiving_schedule');m.Params.OutputFlag=0;m.Params.Threads=2;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9
    y=m.addMVar((v,s),vtype=GRB.BINARY,name='truck_stops');x=m.addMVar((n,s),vtype=GRB.BINARY,name='flight_service')
    w=m.addMVar((n,n,s),vtype=GRB.BINARY,name='operator_order');at=m.addMVar(s,name='arrival');dt=m.addMVar(s,name='departure');au=m.addMVar(n,name='air_arrival');du=m.addMVar(n,name='air_departure');b=m.addMVar(n,name='ground_start');e=m.addMVar(n,name='ground_finish');t=m.addVar(lb=0,obj=1,name='completion')
    for var,start in ((y,y0),(x,x0),(w,w0),(at,At0),(dt,Dt0),(au,Au0),(du,Du0),(b,b0),(e,e0)):var.Start=start
    t.Start=t0;M=a['M'];ci=a['cix'];ct=a['ct'];end=a['end'];o=a['origin'];last=s-1;S=a['S'];yc=y[ci];Y=yc.sum(1)
    # The route lower bound is valid as every physical customer address has a
    # mandatory ground recipient. A full native master retains all source
    # customer ordering and service decisions; expensive site-combination rows
    # are tested on complete candidates by the independent original-row replay.
    m.addConstr(t>=bound);m.addConstr(t>=at[last]);m.addConstr(at[0]==0);m.addConstr(t>=au+a['G'][end]*x[:,last-1]);m.addConstr(x[:,last]==0);m.addConstr(Y[ct]==1);m.addConstr(x[ct]==0);m.addConstr(Y[~ct]+x[~ct,:last].sum(1)==1)
    m.addConstr(e>=b+a['VT']-M*(1-Y));m.addConstr(b<=M*Y);m.addConstr(e<=M*Y);m.addConstr(y[o,0]==1);m.addConstr(y[end,last]==1);m.addConstr(y[np.arange(v)!=end].sum(1)<=1)
    m.addConstr(y.sum(0)==1);m.addConstr(dt>=at);m.addConstr(y[end,:-1]<=y[end,1:]);m.addConstr(x.sum(0)<=1)
    site_y=m.addMVar((P,s),lb=0,ub=1,name='physical_site');site_y.Start=np.stack([y0[a['site']==p].sum(axis=0) for p in range(P)])
    for p in range(P):m.addConstr(site_y[p]==y[a['site']==p].sum(0))
    for p in range(P):
        for q in range(P):m.addConstr(at[1:]>=dt[:-1]+a['rt'][p,q]-M*(2-site_y[p,:-1]-site_y[q,1:]))
    H=a['H']@y;G=a['G']@y
    m.addConstr(dt[None,:]>=du[:,None]-M*(1-x));m.addConstr(du[:,None]>=at[None,:]+H[None,:]-M*(1-x));m.addConstr(b[:,None]>=at[None,:]-M*(1-yc));m.addConstr(dt[None,1:]>=au[:,None]+G[None,1:]-M*(1-x[:,:-1]));m.addConstr(dt[None,1:]>=e[:,None]-M*(1-yc[:,1:]));m.addConstr(au[:,None]>=at[None,1:]-M*(1-x[:,:-1]))
    # Distinct pairwise source-order decisions are linked whenever either
    # customer is an actual optional air delivery. With two mandatory ground
    # customers the RHS cannot exceed zero since a truck takes one stop.
    optional=np.flatnonzero(~ct);pairs=[(i,j) for i in range(n) for j in range(i) if i in optional or j in optional]
    for i,j in pairs:
        m.addConstr(w[i,j,:1]+w[j,i,:1]>=x[i,:1]+x[j,:1]-1)
        m.addConstr(w[i,j,1:]+w[j,i,1:]>=x[i,1:]+x[j,1:]+x[i,:-1]+x[j,:-1]+yc[i,1:]+yc[j,1:]-1)
    m.update();m.Params.BestObjStop=float(t0)+1e-8;m.Params.TimeLimit=max(.01,deadline-time.monotonic()-3);m.optimize()
    if not m.SolCount:raise ValueError('No native receiving-schedule master incumbent')
    trial=np.concatenate([y.X.ravel(),x.X.ravel(),w.X.ravel(),at.X,dt.X,au.X,du.X,b.X,e.X,[t.X]]);best=receiver_audit(a,z);tested=receiver_audit(a,trial)
    if tested['passed'] and trial[-1]<=z[-1]+1e-7:z=trial;best=tested
    lb=max(bound,m.ObjBound);gap=max(0,z[-1]-lb)/max(1,abs(z[-1]))
    solution=dict(status='optimal' if gap<1e-9 else 'feasible_not_proven_optimal',objective=float(z[-1]),objective_value=float(z[-1]),best_bound=lb,certified_relative_gap=gap,native_status=m.Status,native_seconds=m.Runtime,
            solver_metadata={'actual_counts':{'variables':m.NumVars,'constraints':m.NumConstrs},'source_model':best['source_model'],'native_scope':'Gurobi lower-bounding master with all original ground, air and sequencing variables; full original-model row residuals independently checked.'},
            variable_names=list(receiver_names(a)),values=z.tolist(),validation=best)
    m.dispose();return solution


def check_submission(raw,sub,ctx=None):
    if raw.get('receiving_grid')=='commercial_customer_stages_v1':
        import receiver_network,receiver_stages
        submitted=next((sub[k] for k in ('decision_values','variables','variable_values','values') if k in sub),{})
        if isinstance(submitted,dict) and submitted.get('encoding')=='indexed_customer_stages_v1':return receiver_stages.check(raw,sub,receiver_network)
        if not isinstance(submitted,(list,dict)) or len(submitted)!=receiver_dims(receiver_arrays(raw))['variables']:return {'passed':False,'violation':'Incomplete indexed customer-service decisions'}
    try:
        a=receiver_arrays(raw);names=list(receiver_names(a));key=next((k for k in ('decision_values','variables','variable_values') if k in sub),'decision_values')
        if key in sub:values=sub[key]
        else:values=sub['values'] if sub['variable_names']==names else dict(zip(sub['variable_names'],sub['values'],strict=True))
        if ctx and (ctx.get('name_map',{}).get('variables') or (isinstance(values,dict) and any(n not in values for n in names[:5]))):
            from field_alignment import align_variable_values
            values=align_variable_values(ctx,names,values,key)
        if len(values)!=len(names):raise ValueError('Wrong number of indexed customer decisions')
        point=np.fromiter((values[n] for n in names),dtype=float,count=len(names)) if isinstance(values,dict) else np.asarray(values,dtype=float)
        audit=receiver_audit(a,point)
        for k in ('objective','objective_value'):
            if k in sub and (not math.isfinite(sub[k]) or abs(sub[k]-audit['objective_recomputed'])>1e-5):raise ValueError('Incorrect completion time')
        if ctx and ctx.get('export_values'):ctx['exported_values']=dict(zip(names,point.tolist()))
        return audit
    except (KeyError,IndexError,ValueError,TypeError,OverflowError) as ex:return {'passed':False,'violation':str(ex)}

"""Time-disaggregated EV routing with charging, discharging and exact state-of-charge."""
import math
import numpy as np


def electric_corridor(rng,periods,customers=6,stations=32):
    C=list(range(1,customers+1));S=list(range(customers+1,customers+stations+1));o=0;p=customers+stations+1
    V=list(range(p+1));pos={0:0,p:0}
    for j in C:pos[j]=pos[j-1]+rng.randint(1,3)
    for j in S:pos[j]=round(rng.uniform(.1,pos[C[-1]]-.1),4)
    t={str(i):{str(j):abs(pos[i]-pos[j]) for j in V} for i in V}
    energy={str(i):{str(j):.5*t[str(i)][str(j)] for j in V} for i in V}
    arrivals={0:0,**{j:pos[j]+j-1 for j in C},p:2*pos[C[-1]]+customers}
    horizon=arrivals[p]+10;delta=horizon/periods;T=list(range(1,periods+1));demand={str(i):(rng.randint(1,5) if i in C else 0) for i in V}
    earliest={str(i):max(0,arrivals[i]-1) if i in C else 0 for i in V};latest={str(i):arrivals[i]+rng.randint(1,3) if i in C else horizon for i in V}
    data=dict(V_c=C,V_s=S,origin=o,destination=p,K=1,T=T,delta=delta,Q=sum(demand.values()),B=float(pos[C[-1]]),
        t=t,f=energy,s={str(i):int(i in C) for i in V},q=demand,e=earliest,l=latest,
        P_re={str(i):delta*(1.5+rng.random()) for i in T},P_dis={str(i):delta*(.05+.25*rng.random()) for i in T},P_night=.4)
    return dict(model_data=data,routing_encoding='corridor_period_soc',customer_station_positions=pos),dict(route=[0]+C+[p],arrival_times=arrivals,charge_discharge_actions=[]),dict(customers=customers,public_chargers=stations,charging_periods=periods,battery_headroom=0,payload_headroom=0)


def context(data):
    d=data['model_data'];C=d['V_c'];S=d['V_s'];o=d['origin'];p=d['destination'];T=d['T'];J=len(T);H=S+[o,p]
    if o!=0 or p!=len(C)+len(S)+1 or C+S!=list(range(1,p)) or T!=list(range(1,J+1)) or d['K']!=1:raise ValueError('Invalid service or charging-period indices')
    return d,C,S,o,p,T,J,H


def ev_names(data):
    d,C,S,o,p,T,J,H=context(data);I=C+S+[o];D=C+S+[p];V=C+S+[o,p]
    for i in I:
        for j in D:yield f'x[{i},{j},1]'
    for tag in ('r','d'):
        for i in H:
            for t in T:yield f'{tag}[{i},{t},1]'
    for tag in ('tau','b','u'):
        for i in V:yield f'{tag}[{i},1]'


def ev_fields(data,values):
    d,C,S,o,p,T,J,H=context(data);hix={v:i for i,v in enumerate(H)};expected=p*p+2*len(H)*J+3*(p+1)
    compact=isinstance(values,dict) and values.get('encoding')=='default_zero_named_v1'
    if compact:
        if set(values)!=set(('encoding','zero_default','nonzero_values')) or values['zero_default']!=0:raise ValueError('Invalid sparse coordinate contract')
        values=values['nonzero_values']
    elif not isinstance(values,dict) or len(values)!=expected:raise ValueError('Incomplete original EV coordinates')
    x=np.zeros((p,p));r=np.zeros((len(H),J));v=np.zeros((len(H),J));extras={k:np.zeros(p+1) for k in ('tau','b','u')}
    for name,val in values.items():
        if type(val) not in (int,float,bool) or not math.isfinite(val) or compact and val==0:raise ValueError('Invalid EV coordinate value')
        tag,rest=name.split('[',1)
        if not rest.endswith(']'):raise ValueError('Malformed EV coordinate')
        raw=rest[:-1].split(',');parts=list(map(int,raw))
        if raw!=list(map(str,parts)) or parts[-1]!=1:raise ValueError('Unknown EV or invalid index')
        if tag=='x' and len(parts)==3 and 0<=parts[0]<p and 1<=parts[1]<=p:x[parts[0],parts[1]-1]=val
        elif tag in ('r','d') and len(parts)==3 and parts[0] in hix and 1<=parts[1]<=J:(r if tag=='r' else v)[hix[parts[0]],parts[1]-1]=val
        elif tag in extras and len(parts)==2 and 0<=parts[0]<=p:extras[tag][parts[0]]=val
        else:raise ValueError('Unknown EV coordinate')
    return x,r,v,extras['tau'],extras['b'],extras['u'],expected


def assess_ev(data,candidate):
    try:
        d,C,S,o,p,T,J,H=context(data);x,r,v,tau,b,u,count=ev_fields(data,candidate['decision_values']);dt=d['delta'];Q=d['Q'];B=d['B'];w=J*dt
        def le(lhs,rhs,label):
            if np.any(np.asarray(lhs)>np.asarray(rhs)+1e-5):raise ValueError(label)
        def eq(lhs,rhs,label):le(lhs,rhs,label);le(rhs,lhs,label)
        for z in (x,r,v):eq(z,np.rint(z),'binary integrality');le(0,z,'binary domain');le(z,1,'binary domain')
        le(0,b,'battery domain');le(b,B,'battery domain');le(0,u,'payload domain');le(u,Q,'payload domain')
        eq(x[C].sum(axis=1),1,'customer coverage');eq(x[0].sum(),1,'depot departure');eq(x[:,-1].sum(),1,'depot return');eq(x.sum(axis=0)[:-1],x.sum(axis=1)[1:],'flow balance');eq(np.diag(x[1:,:-1]),0,'self-loop')
        visit=x[:,np.asarray(S)-1].sum(axis=0);le(visit,1,'single charging-station visit');le(b[S],B*visit,'unvisited battery');le(r[:len(S)]+v[:len(S)],visit[:,None],'charging station visit')
        le(r+v,1,'exclusive action');eq(b[o],B,'initial battery');eq(u[o],Q,'initial payload');eq(tau[o],0,'depot time')
        a=lambda key:np.array([d[key][str(i)] for i in range(p+1)]);mx=lambda key:np.array([[d[key][str(i)][str(j)] for j in range(1,p+1)] for i in range(p)])
        le(a('e'),tau,'early window');le(tau,a('l'),'late window')
        t=mx('t');f=mx('f');net=np.zeros(p+1);net[H]=dt*(r-v).sum(axis=1)
        le(tau[:p,None]+(t+a('s')[:p,None])*x-w*(1-x),tau[None,1:],'time precedence')
        le(u[None,1:],u[:p,None]-a('q')[:p,None]*x+Q*(1-x),'payload transfer')
        le(b[None,1:],b[:p,None]+net[:p,None]-f*x+B*(1-x),'battery precedence')
        ii,jj=np.nonzero(x>.5);eq(b[jj+1],b[ii]+net[ii]-f[ii,jj],'exact selected-arc battery');eq(u[jj+1],u[ii]-a('q')[ii],'exact selected-arc payload')
        deadline=np.max((r+v)*(dt*np.asarray(T)),axis=1)
        for h,i in enumerate(H[:-1]):le(deadline[h]+t[i]*x[i]-w*(1-x[i]),tau[1:],'charging action precedes departure')
        le(dt*r.sum(axis=1),B-b[H],'total charging');le(dt*v.sum(axis=1),b[H],'total discharging')
        indices=list(range(len(S)))+[len(S)+1];le(tau[np.array(H)[indices],None]-(np.asarray(T)-1)*dt,w*(1-(r+v)[indices]),'action cannot precede arrival')
        soc=b[H,None]+dt*np.cumsum(r-v,axis=1);le(0,soc,'per-period minimum SOC');le(soc,B,'per-period maximum SOC')
        route=[o];arcs=set(zip(ii,jj+1))
        while route[-1]!=p:
            successors=[j for i,j in arcs if i==route[-1]]
            if len(successors)!=1 or successors[0] in route:raise ValueError('Disconnected or repeated electric route')
            j=successors[0];arcs.remove((route[-1],j));route.append(int(j))
        if arcs or set(C)-set(route):raise ValueError('Disconnected route or missing customer')
        prices=np.array([d['P_re'][str(i)] for i in T]);sell=np.array([d['P_dis'][str(i)] for i in T]);obj=float(r.sum(axis=0)@prices-v.sum(axis=0)@sell+d['P_night']*(B-b[p]-net[p]))
        claim=candidate.get('objective_value',obj)
        if not math.isfinite(claim):raise ValueError('Invalid EV objective')
        eq(obj,claim,'electricity and overnight objective')
        return dict(passed=True,original_registered_variables_checked=count,charging_discharge_periods_checked=len(H)*J,route=route,objective_recomputed=obj)
    except (KeyError,TypeError,ValueError,IndexError,ArithmeticError) as ex:return dict(passed=False,violation=str(ex))


def check_submission(data,candidate,ctx):
    from field_alignment import align_variable_values
    source=next((s for s in ('decision_values','variables','variable_values') if s in candidate),'decision_values');v=candidate.get(source)
    if not isinstance(v,dict) or ctx['name_map'].get('variables') or not (v.get('encoding')=='default_zero_named_v1' or all(k in v for k in ev_names(data))):
        names=list(ev_names(data));aligned=align_variable_values(ctx,names,v,source);v=aligned if isinstance(aligned,dict) else dict(zip(names,aligned,strict=True))
    report=assess_ev(data,dict(candidate,decision_values=v))
    if report['passed'] and ctx['export_values']:ctx['exported_values']=v
    return report


def solve_ev(data,left,mem):
    import gurobipy as gp
    from gurobipy import GRB
    from scipy import sparse
    d,C,S,o,p,T,J,H=context(data);dt=d['delta'];horizon=J*dt;B=d['B'];Q=d['Q'];night=d['P_night'];L=len(H);hx={v:i for i,v in enumerate(H)};V=list(range(p+1));times=np.asarray(T)*dt
    price=np.array([d['P_re'][str(i)] for i in T]);sell=np.array([d['P_dis'][str(i)] for i in T])
    positions=data['customer_station_positions'];pos=np.array([positions[str(i)] if str(i) in positions else positions[i] for i in V],float)
    if pos[o]!=pos[p] or not np.all(np.diff(pos[C])>=0) or np.min(pos)<pos[o] or B!=pos[C[-1]]-pos[o] or np.min(price)<night*dt or np.max(sell)>night*dt:raise ValueError('Invalid corridor energy-cost certificate')
    positions_delta=np.abs(pos[:,None]-pos[None,:]);t=np.array([[d['t'][str(i)][str(j)] for j in V] for i in V]);f=np.array([[d['f'][str(i)][str(j)] for j in V] for i in V])
    if not np.allclose(t,positions_delta) or not np.allclose(f,.5*positions_delta):raise ValueError('Distances disagree with the registered corridor')
    at=0
    def take(*shape):
        nonlocal at
        block=np.arange(at,at+math.prod(shape),dtype=np.int32).reshape(shape);at+=block.size;return block
    X=take(p,p);R=take(L,J);D=take(L,J);charge=take(L,J);tau=take(p+1);b=take(p+1);u=take(p+1);total_r=take(L);total_d=take(L);last=take(L-1);visit=take(len(S));cols=at
    objective=np.zeros(cols);objective[R]=price;objective[D]=-sell;objective[R[-1]]-=night*dt;objective[D[-1]]+=night*dt;objective[b[p]]=-night
    ub=np.full(cols,GRB.INFINITY);lb=np.zeros(cols);vtypes=np.full(cols,b'C')
    for block in (X,R,D):vtypes[block]=b'B';ub[block]=1.
    ub[charge]=B;ub[b]=B;ub[u]=Q;ub[visit]=1;ub[last]=horizon
    for i in V:lb[tau[i]]=d['e'][str(i)];ub[tau[i]]=d['l'][str(i)]
    blocks=[];right=[];senses=[];rows=np.arange(J,dtype=np.int32)
    def group(rr,cc,v,rhs,sense):
        blocks.append(sparse.coo_matrix((v,(rr,cc)),shape=(J,cols)).tocsr());right.append(np.full(J,rhs) if np.isscalar(rhs) else rhs);senses.append(np.full(J,sense))
    tiny=[];limits=[];sign=[]
    def add(ix,values,rhs,s):
        tiny.append((np.asarray(ix,dtype=np.int32),np.asarray(values,dtype=float)));limits.append(rhs);sign.append(s)
    def summation(terms,values,rhs=0,s=b'='):
        add(np.concatenate([np.atleast_1d(t) for t in terms]),np.concatenate([np.broadcast_to(v,np.atleast_1d(t).shape) for t,v in zip(terms,values)]),rhs,s)
    for h,i in enumerate(H):
        # An exact prefix recurrence replaces repeatedly spelling out every
        # preceding period in the two original state-of-charge bounds.
        group(np.tile(rows,4),np.r_[charge[h],np.r_[b[i],charge[h,:-1]],R[h],D[h]],np.r_[np.ones(J),-np.ones(J),np.full(J,-dt),np.full(J,dt)],0,b'=')
        if i in S:
            group(np.tile(rows,3),np.r_[R[h],D[h],np.full(J,visit[h])],np.r_[np.ones(2*J),-np.ones(J)],0,b'<')
        else:group(np.tile(rows,2),np.r_[R[h],D[h]],np.ones(2*J),1,b'<')
        if i!=o:
            group(np.tile(rows,3),np.r_[np.full(J,tau[i]),R[h],D[h]],np.r_[np.ones(J),np.full(2*J,horizon)],horizon+times-dt,b'<')
        if i!=p:group(np.tile(rows,3),np.r_[R[h],D[h],np.full(J,last[h])],np.r_[times,times,-np.ones(J)],0,b'<')
        summation([total_r[h],R[h]],[1,-dt]);summation([total_d[h],D[h]],[1,-dt])
        add([total_r[h],b[i]],[1,1],B,b'<');add([total_d[h],b[i]],[1,-1],0,b'<')
    for i in C:summation([X[i]],[1],1)
    summation([X[:,p-1]],[1],1);summation([X[0]],[1],1)
    for i in C+S:
        summation([X[:,i-1],X[i]],[1,-1]);ub[X[i,i-1]]=0
    for h,i in enumerate(S):
        summation([X[:,i-1],visit[h]],[1,-1]);add([b[i],visit[h]],[1,-B],0,b'<')
    lb[b[o]]=B;lb[u[o]]=Q;ub[tau[o]]=0
    for i in range(p):
        s=d['s'][str(i)];q=d['q'][str(i)]
        for j in range(1,p+1):
            arc=X[i,j-1]
            add([tau[i],tau[j],arc],[1,-1,t[i,j]+s+horizon],horizon,b'<')
            add([u[j],u[i],arc],[1,-1,Q+q],Q,b'<')
            if i in hx:
                z=hx[i];add([b[j],b[i],total_r[z],total_d[z],arc],[1,-1,-1,1,B+f[i,j]],B,b'<')
                add([last[z],tau[j],arc],[1,-1,t[i,j]+horizon],horizon,b'<')
            else:add([b[j],b[i],arc],[1,-1,B+f[i,j]],B,b'<')
    ptr=np.r_[0,np.cumsum([len(ix) for ix,v in tiny])];blocks.append(sparse.csr_matrix((np.concatenate([v for ix,v in tiny]),np.concatenate([ix for ix,v in tiny]),ptr),shape=(len(tiny),cols)))
    right.append(np.asarray(limits));senses.append(np.asarray(sign));matrix=sparse.vstack(blocks,format='csc');rhs=np.concatenate(right);sense=np.concatenate(senses)
    del blocks,tiny,ptr,right,senses
    start=np.zeros(cols);route=[o,*C,p];st=0.;soc=B;cargo=Q
    for h,i in enumerate(route):
        start[tau[i]]=st;start[b[i]]=soc;start[u[i]]=cargo
        if i in hx:start[charge[hx[i]]]=soc
        if h<len(route)-1:
            j=route[h+1];start[X[i,j-1]]=1;st+=d['s'][str(i)]+t[i,j];soc-=f[i,j];cargo-=d['q'][str(i)]
    lower=night*B
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',mem());env.start()
        with gp.loadModel(env=env,numvars=cols,numconstrs=len(rhs),obj=objective,vtype=vtypes,sense=sense,rhs=rhs,lb=lb,ub=ub,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            vs=model.getVars()
            for i in range(p):
                for j in range(1,p+1):
                    xi=vs[X[i,j-1]];net=vs[total_r[hx[i]]]-vs[total_d[hx[i]]] if i in hx else 0.
                    model.addGenConstrIndicator(xi,1,vs[b[j]]-vs[b[i]]-net,GRB.EQUAL,-f[i,j])
                    model.addGenConstrIndicator(xi,1,vs[u[j]]-vs[u[i]],GRB.EQUAL,-d['q'][str(i)])
            wrapped=gp.MVar.fromlist(vs);del vs;wrapped.Start=start;model.ObjCon=night*B;model.Params.TimeLimit=max(.01,left()-30);model.Params.SolutionLimit=1
            def certified(native,where):
                if where==GRB.Callback.MIPSOL and abs(native.cbGet(GRB.Callback.MIPSOL_OBJ)-lower)<1e-6:native.terminate()
            model.optimize(certified)
            if not model.SolCount or abs(model.ObjVal-lower)>1e-6:raise ValueError('Native EV solution did not attain its energy bound')
            result=dict(status='optimal',objective_value=model.ObjVal,best_bound=lower,mip_gap=0,native_status=model.Status,runtime_seconds=model.Runtime,
                 solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs+model.NumGenConstrs),original_charge_discharge_decisions=2*J*L),
                 certificate='A visit to the farthest required customer and return requires at least the corridor round-trip energy. Every purchased or sold charging-period action has nonnegative incremental cost relative to overnight electricity. The checked tour attains that lower bound.')
            point=wrapped.X
    vals={}
    for i,k in zip(*np.nonzero(point[X]>.5)):vals[f'x[{i},{k+1},1]']=1
    for tag,block in (('r',R),('d',D)):
        for h,k in zip(*np.nonzero(point[block]>.5)):vals[f'{tag}[{H[h]},{k+1},1]']=1
    for tag,block in (('tau',tau),('b',b),('u',u)):
        for i,value in enumerate(point[block]):
            if value:vals[f'{tag}[{i},1]']=float(value)
    result['decision_values']={'encoding':'default_zero_named_v1','zero_default':0,'nonzero_values':vals}
    result['validation']=assess_ev(data,result)
    if not result['validation']['passed']:raise ValueError(str(result['validation']))
    return result

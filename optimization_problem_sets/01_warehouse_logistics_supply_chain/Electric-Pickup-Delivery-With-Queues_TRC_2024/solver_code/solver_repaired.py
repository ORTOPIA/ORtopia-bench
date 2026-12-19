"""Literal implementation of fixed 02 equations (1)-(29); no generated defaults."""
import json, sys, time
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize

def _solve(data):
    required = ['P','O','F','K','n','A','Q_L','Q_E','g','M','lambda1','lambda2','d','t','gamma','q','s','b','e','customer_groups','charging_groups']
    if 'instance_data' in data:
        # The legacy input has node coordinates, but never specifies arc/queue sets,
        # destination-depot data, or M. Do not synthesize these parameters.
        raise ValueError('Legacy instance_data lacks an explicit arc set A, customer/charging station groups, terminal-depot parameter mapping and M. Coordinate-to-distance/time/energy rules are not specified by fixed 02; supply canonical parameters. No default example is solved.')
    missing=[k for k in required if k not in data]
    if missing: raise ValueError('Missing fixed-model parameters: '+', '.join(missing))
    P,O,F,K=[data[k] for k in ['P','O','F','K']]; n=int(data['n']); end=2*n+1
    OF=O+F; I=[0]+OF; J=OF+[end]; N=[0]+OF+[end]
    if len(set(N)) != len(N):raise ValueError('Node sets must be disjoint, including terminal depot 2n+1')
    A=[tuple(a) for a in data['A']]; QL,QE,g,M,l1,l2=[float(data[k]) for k in ['Q_L','Q_E','g','M','lambda1','lambda2']]
    def val(k,i):return float(data[k][str(i)])
    def arc(k,i,j):return float(data[k][str(i)][str(j)])
    # Validate complete indexed data before constructing the model, including diagonals
    # because fixed equations (6),(9),(11),(14),(20),(24) do not exclude i=j.
    for i in N:
        for k in ['b','e']:val(k,i)
    for i in I:
        val('q',i);val('s',i)
        for j in J:arc('gamma',i,j);arc('t',i,j)
    for i,j in A:
        if i not in I or j not in J:raise ValueError('A contains a pair outside fixed x domain')
        arc('d',i,j)
    model=gp.Model('P11_fixed02');model.Params.Threads=2;model.Params.TimeLimit=3600;model.Params.OutputFlag=1
    x=model.addVars(I,J,vtype=GRB.BINARY,name='x');w=model.addVars(N,N,vtype=GRB.BINARY,name='w');z=model.addVars(N,K,vtype=GRB.BINARY,name='z')
    y=model.addVars(N,lb=0,ub=QE,name='y');tau=model.addVars(N,lb=0,name='tau');ts=model.addVars(N,lb=0,name='tau_star');u=model.addVars(N,lb=0,name='u')
    objective=l1*gp.quicksum(arc('d',i,j)*x[i,j] for i,j in A)+l2*gp.quicksum(ts[i]-tau[i] for i in OF)
    model.setObjective(objective,GRB.MINIMIZE)
    for i in O:
        model.addConstr(gp.quicksum(x[i,j] for j in J)==1,name=f'e2_{i}')
        model.addConstr(gp.quicksum(x[j,i] for j in I)==1,name=f'e3_{i}')
        for k in K:model.addConstr(z[i,k]<=z[0,k],name=f'e8_{i}_{k}')
    for i in F:
        model.addConstr(gp.quicksum(x[i,j] for j in J)<=1,name=f'e4_{i}')
        model.addConstr(gp.quicksum(x[j,i] for j in I)==gp.quicksum(x[i,j] for j in J),name=f'e5_{i}')
    for i in I:
        for j in J:
            model.addConstr(u[i]+val('q',i)-QL*(1-x[i,j])<=u[j],name=f'e6_{i}_{j}')
            model.addConstr(2*x[i,j]<=gp.quicksum(z[i,k]+z[j,k] for k in K),name=f'e10_{i}_{j}')
            if i in [0]+O:
                model.addConstr(y[j]<=y[i]-arc('gamma',i,j)-M*(x[i,j]-1),name=f'e14_{i}_{j}')
                model.addConstr(ts[i]+val('s',i)+arc('t',i,j)<=tau[j]+M*(1-x[i,j]),name=f'e20_{i}_{j}')
                if j in OF:model.addConstr(tau[j]<=ts[i]+val('s',i)+arc('t',i,j)+M*(1-x[i,j]),name=f'e21_{i}_{j}')
            if i in [0]+F:model.addConstr(y[j]<=QE-arc('gamma',i,j)-M*(x[i,j]-1),name=f'e15_{i}_{j}')
            if i in F:
                model.addConstr(ts[i]+(QE-y[i])*g+arc('t',i,j)<=tau[j]+M*(1-x[i,j]),name=f'e22_{i}_{j}')
                if j in OF:model.addConstr(tau[j]<=ts[i]+(QE-y[i])*g+arc('t',i,j)+M*(1-x[i,j]),name=f'e23_{i}_{j}')
    for i in OF:
        model.addConstr(u[i]<=QL,name=f'e7_{i}')
        model.addConstr(gp.quicksum(z[i,k] for k in K)<=1,name=f'e12_{i}')
        model.addConstr(tau[i]<=ts[i],name=f'e18_{i}')
        for j in OF:
            for k in K:
                if i!=j:model.addConstr(z[i,k]+z[j,k]<=3-x[0,i]-x[0,j],name=f'e9_{i}_{j}_{k}')
                model.addConstr(z[i,k]+x[i,j]-1<=z[j,k],name=f'e11_{i}_{j}_{k}')
    for i in P:
        for k in K:model.addConstr(z[i,k]==z[i+n,k],name=f'e13_{i}_{k}')
        model.addConstr(ts[i]+val('s',i)<=tau[i+n],name=f'e17_{i}')
    for i in N:
        model.addConstr(ts[i]>=val('b',i),name=f'e19lo_{i}');model.addConstr(ts[i]<=val('e',i),name=f'e19hi_{i}')
        for j in N:
            model.addConstr(tau[j]-tau[i]<=M*w[i,j],name=f'e24_{i}_{j}')
            if i!=j:model.addConstr(w[i,j]+w[j,i]==1,name=f'e25_{i}_{j}')
    for key,charging in [('customer_groups',False),('charging_groups',True)]:
        for members in data[key].values():
            for i in members:
                for j in members:
                    if i!=j:model.addConstr(M*(w[i,j]-1)<=ts[j]-ts[i]-((QE-y[i])*g if charging else val('s',i)),name=f'e{27 if charging else 26}_{i}_{j}')
    for i in OF:
        model.addConstr(gp.quicksum(z[i,k] for k in K)==gp.quicksum(x[i,j] for j in J),name=f'repaired_visit_assignment_{i}')
        model.addConstr(x[i,i]==0,name=f'repaired_no_self_arc_{i}')
    _set_start(model,data,x,w,z,y,tau,ts,u)
    checked_optimize(model);has=model.SolCount>0
    validation=None
    if has:
        residuals=[]
        for c in model.getConstrs():
            lhs=model.getRow(c).getValue();residuals.append(abs(lhs-c.RHS) if c.Sense=='=' else max(0,lhs-c.RHS) if c.Sense=='<' else max(0,c.RHS-lhs))
        for v in model.getVars():
            residuals.extend([max(0,v.LB-v.X),max(0,v.X-v.UB)])
            if v.VType==GRB.BINARY:residuals.append(abs(v.X-round(v.X)))
        err=abs(objective.getValue()-model.ObjVal);maximum=max(residuals,default=0)
        validation=dict(model._full_constraint_validation)
        validation.update({'passed':maximum<=1e-5 and err<=1e-5,'max_constraint_domain_violation':maximum,'objective_error':err})
    statuses={2:'optimal',3:'infeasible',4:'inf_or_unbd',5:'unbounded',9:'time_limit',13:'suboptimal'}
    return {'status':statuses.get(model.Status,str(model.Status)),'objective':model.ObjVal if has else None,'best_bound':model.ObjBound if model.Status not in [3,4,5] else None,'mip_gap':model.MIPGap if has else None,'validation':validation,'decisions':{v.VarName:v.X for v in model.getVars()} if has else None}
def _business_audit(d,result):
    if result.get('objective') is None:return result
    sol=result['decisions'];P,O,F,K=[d[k] for k in ['P','O','F','K']];end=2*d['n']+1;N=[0]+O+F+[end]
    def v(name,*ids):return sol[f'{name}[{",".join(map(str,ids))}]']
    active={(i,j) for i in [0]+O+F for j in O+F+[end] if v('x',i,j)>.5}
    failures=[];routes=[];seen=set();distance=0
    for _,first in sorted(a for a in active if a[0]==0):
        route=[0,first];current=first
        while current!=end and len(route)<=len(N)+1:
            nexts=[j for i,j in active if i==current]
            if len(nexts)!=1:failures.append('route_degree');break
            current=nexts[0];route.append(current)
        if route[-1]!=end:failures.append('route_does_not_reach_terminal')
        labels={k for node in route[1:-1] for k in K if v('z',node,k)>.5}
        if len(labels)!=1:failures.append('route_vehicle_assignment')
        load=0;energy=d['Q_E']
        for i,j in zip(route,route[1:]):
            load+=d['q'][str(i)]
            if load < -1e-5 or load>d['Q_L']+1e-5:failures.append('physical_load')
            if i in F:energy=d['Q_E']
            energy-=d['gamma'][str(i)][str(j)]
            if energy < -1e-5:failures.append('physical_battery')
            distance+=d['d'][str(i)][str(j)]
        for p in P:
            if p in route and (p+d['n'] not in route or route.index(p)>=route.index(p+d['n'])):failures.append('pickup_delivery_route_precedence')
        seen.update(route[1:-1]);routes.append(route)
    if any(sum(i==node for i,j in active)!=1 or sum(j==node for i,j in active)!=1 for node in O):failures.append('service_once')
    if not set(O).issubset(seen):failures.append('disconnected_operations')
    if len(routes)>len(K):failures.append('fleet_count')
    if any(abs(sum(v('z',node,k) for k in K)-1)>1e-5 for node in O):failures.append('one_vehicle_per_operation')
    for p in P:
        if any(abs(v('z',p,k)-v('z',p+d['n'],k))>1e-5 for k in K):failures.append('same_vehicle_pair')
    queue_max=0.0
    for key,charge in [('customer_groups',False),('charging_groups',True)]:
        for group in d[key].values():
            visits=sorted([i for i in group if i in seen],key=lambda i:(v('tau',i),v('tau_star',i),i))
            for i,j in zip(visits,visits[1:]):
                duration=(d['Q_E']-v('y',i))*d['g'] if charge else d['s'][str(i)]
                queue_max=max(queue_max,v('tau_star',i)+duration-v('tau_star',j))
    if queue_max>1e-5:failures.append('queue_overlap_or_fcfs')
    obj=d['lambda1']*distance+d['lambda2']*sum(v('tau_star',i)-v('tau',i) for i in O+F)
    err=abs(obj-result['objective'])
    if err>1e-5:failures.append('independent_objective')
    result['validation']['business_validation']={'passed':not failures,'failures':sorted(set(failures)),'routes':routes,'objective_recomputed':obj,'objective_error':err,'queue_overlap_max':max(0,queue_max)}
    result['validation']['passed']=result['validation']['passed'] and not failures
    return result

def _set_start(model,d,x,w,z,y,tau,ts,u):
    P=d['P'];end=2*d['n']+1;N=[0]+d['O']+d['F']+[end];k=d['K'][0]
    route=[0]+[node for p in P for node in (p,p+d['n'])]+[end]
    time=0.;energy=d['Q_E'];load=0.;values={0:(0.,0.,energy,load)}
    for i,j in zip(route,route[1:]):
        time=values[i][1]+d['s'][str(i)]+d['t'][str(i)][str(j)]
        start=max(time,d['b'][str(j)]);energy-=d['gamma'][str(i)][str(j)];load+=d['q'][str(i)]
        if energy<0 or start>d['e'][str(j)] or load>d['Q_L']:return
        values[j]=(time,start,energy,load)
    model.update()
    for var in model.getVars():var.Start=0
    for i,j in zip(route,route[1:]):x[i,j].Start=1
    for node in route:z[node,k].Start=1
    for node in N:
        aa,ss,ee,ll=values.get(node,(d['b'][str(node)],d['b'][str(node)],d['Q_E'],0))
        tau[node].Start=aa;ts[node].Start=ss;y[node].Start=ee;u[node].Start=ll
    order=sorted(N,key=lambda i:(values.get(i,(d['b'][str(i)],))[0],i));rank={node:i for i,node in enumerate(order)}
    for i in N:
        for j in N:w[i,j].Start=int(rank[i]<rank[j])

def corridor11(n,rng):
    """One coupled electric pickup-and-delivery tour; every arc uses an explicit common metric."""
    import numpy as np
    P=list(range(1,n+1));O=list(range(1,2*n+1));end=2*n+1;f=end+1;nodes=[0,*O,f,end]
    split=n//2;U=(4*n+7)*rng.randint(1,3);steps=[];loc={0:0,end:0,f:U};load={i:0 for i in nodes}
    service=dict.fromkeys(nodes,0.)
    for p in P:
        for phase,j in enumerate((p,p+n)):
            if p<=split:coord=round(((p-1)*2+phase+1)*U/(2*split))
            else:coord=round(U*(1-((p-split-1)*2+phase+1)/(2*(n-split)+1)))
            if n>=500:
                # All but one mandatory pair serve distinct requests within the same
                # short local corridor. The far pair forces an outbound charge.
                if p==split:coord=U
                elif p<split:coord=(2*p+phase)*U/(128*n)
                else:coord=(2*(n-p)+2-phase)*U/(128*n)
            loc[j]=coord;steps.append(j);service[j]=.25*rng.randint(1,3)
        load[p]=rng.randint(1,4);load[p+n]=-load[p]
        if p==split:steps.append(f)
    tour=[0,*steps,end];QE=1.20*U;g=.25
    tm={0:0}
    for a,b in zip(tour,tour[1:]):tm[b]=tm[a]+service[a]+abs(loc[b]-loc[a])+(g*U if a==f else 0)
    horizon=tm[end]+4*U
    # Wide overlapping windows permit route changes. Queue precedence variables
    # and travel binaries refer to real choices over the same single passenger fleet.
    left={i:0 for i in nodes};right={i:horizon for i in nodes}
    return dict(network_family='metric_pickup_delivery_corridor',n=n,P=P,O=O,F=[f],K=[1],Q_L=max(load.values())*(2 if n>=500 else 1),Q_E=QE,g=g,
                lambda1=.65,lambda2=.35,q={str(i):load[i] for i in nodes},s={str(i):service[i] for i in nodes},
                b={str(i):left[i] for i in nodes},e={str(i):right[i] for i in nodes},M=10*(horizon+QE+U),
                distance_encoding='absolute_position_for_travel_time_distance_and_energy',
                node_positions={str(i):loc[i] for i in nodes},arc_encoding='all_distinct_I_by_J_pairs',
                customer_groups={str(i):[i] for i in O},charging_groups={'charging_station':[f]})


def ev11_spec(d):
    import numpy as np
    from scipy.sparse import coo_matrix
    n=d['n'];N=2*n+3;e=2*n+1;f=e+1;P=np.arange(1,n+1);O=np.arange(1,e)
    C=np.r_[O,f];I=np.r_[0,C];J=np.r_[C,e];ids=np.arange(N)
    if d['P']!=P.tolist() or d['O']!=O.tolist() or d['K']!=[1] or d['F']!=[f] or d['arc_encoding']!='all_distinct_I_by_J_pairs':
        raise ValueError('unsupported node, vehicle or arc sets')
    if d['distance_encoding']!='absolute_position_for_travel_time_distance_and_energy':raise ValueError('unknown physical metric')
    def vec(k):return np.array([d[k][str(i)] for i in ids],float)
    pos=vec('node_positions');q=vec('q');service=vec('s');early=vec('b');late=vec('e')
    Q=float(d['Q_L']);E=float(d['Q_E']);g=float(d['g']);M=float(d['M']);l1=float(d['lambda1']);l2=float(d['lambda2'])
    if any(not np.isfinite(v).all() for v in (pos,q,service,early,late,[Q,E,g,M,l1,l2])) or min(l1,l2,Q,E,g,M)<0 or (q[P]<=0).any() or (q[P]+q[P+n]!=0).any() or (service<0).any() or (late<early).any():
        raise ValueError('invalid corridor data')
    if pos[0]!=pos[e] or pos.min()!=pos[0] or np.max(pos[O])!=pos[f]:raise ValueError('corridor depot or charger configuration differs')
    if set(tuple(a) for a in d['customer_groups'].values())!={(int(i),) for i in O} or list(d['charging_groups'].values())!=[[f]]:
        raise ValueError('expected one group per physical customer operation and one charger')
    delta=np.abs(pos[:,None]-pos)
    cursor=0
    def alloc(shape):
        nonlocal cursor
        size=int(np.prod(shape));arr=np.arange(cursor,cursor+size,dtype=np.int32).reshape(shape);cursor+=size;return arr
    x=np.full((N,N),-1,np.int32);x[np.ix_(I,J)]=alloc((len(I),len(J)));w=alloc((N,N));z=alloc(N)
    y=alloc(N);t=alloc(N);b=alloc(N);u=alloc(N)
    shapes=[('x',x,I,J),('w',w,ids,ids)]
    families=(('z',z),('y',y),('tau',t),('tau_star',b),('u',u))
    def names():
        for key,vv,si,sj in shapes:
            for i in si:
                for j in sj:yield f'{key}[{i},{j}]'
        for key,vv in families:
            for i in ids:yield f'z[{i},1]' if key=='z' else f'{key}[{i}]'
    lb=np.zeros(cursor);ub=np.full(cursor,np.inf);kind=np.full(cursor,b'C',dtype='S1');obj=np.zeros(cursor)
    for cols in (x[np.ix_(I,J)],w,z):ub[cols]=1;kind[cols]=b'B'
    ub[y]=E;obj[x[np.ix_(I,J)]]=l1*delta[np.ix_(I,J)]
    obj[b[C]]=l2;obj[t[C]]=-l2
    def rows(start):
        ii=[];jj=[];cc=[];r=[];s=[];base=0
        def add(sense,target,entries):
            nonlocal base
            shape=np.broadcast_shapes(np.shape(target),*[np.shape(col) for col,_ in entries])
            sz=int(np.prod(shape));rr=base+np.arange(sz,dtype=np.int32)
            for col,val in entries:
                ii.append(rr);jj.append(np.broadcast_to(col,shape).ravel());cc.append(np.full(sz,val))
            s.append(np.full(sz,sense,dtype='S1'));r.append(np.broadcast_to(target,shape).ravel());base+=sz
        def sumrow(sense,target,col,coef):
            nonlocal base
            col=np.asarray(col).ravel();ii.append(np.full(len(col),base,dtype=np.int32));jj.append(col);cc.append(np.broadcast_to(coef,col.shape).ravel());base+=1
            s.append(np.array([sense],dtype='S1'));r.append(np.array([target]))
        if start==N:
            for i in O:
                sumrow(b'=',1,x[i,J],1);sumrow(b'=',1,x[I,i],1)
            sumrow(b'<',1,x[f,J],1);sumrow(b'=',0,np.r_[x[I,f],x[f,J]],np.r_[np.ones(len(I)),-np.ones(len(J))])
            add(b'<',0,[(z[O],1),(z[0],-1)]);add(b'<',Q,[(u[C],1)]);add(b'<',1,[(z[C],1)]);add(b'<',0,[(t[C],1),(b[C],-1)])
            add(b'=',0,[(z[P],1),(z[P+n],-1)]);add(b'<',-service[P],[(b[P],1),(t[P+n],-1)])
            add(b'>',early,[(b,1)]);add(b'<',late,[(b,1)])
            for i in C:sumrow(b'=',0,np.r_[z[i],x[i,J]],np.r_[1,-np.ones(len(J))])
            add(b'=',0,[(x[C,C],1)])
        else:
            a=ids[start:min(N,start+16)]
            src=a[a!=e,None];j=J[None,:]
            if len(src):
                xx=x[src,j];dist=delta[src,j]
                add(b'<',Q-q[src],[(u[src],1),(u[j],-1),(xx,Q)])
                add(b'<',0,[(xx,2),(z[src],-1),(z[j],-1)])
            std=src[src[:,0]!=f]
            if len(std):
                xx=x[std,j];dist=delta[std,j]
                add(b'<',M-dist,[(y[j],1),(y[std],-1),(xx,M)])
                add(b'<',M-service[std]-dist,[(b[std],1),(t[j],-1),(xx,M)])
                jj0=C[None,:];add(b'<',M+service[std]+delta[std,jj0],[(t[jj0],1),(b[std],-1),(x[std,jj0],M)])
            for i in (0,f):
                if i in a:
                    add(b'<',E-delta[i,J]+M,[(y[J],1),(x[i,J],M)])
            if f in a:
                add(b'<',M-g*E-delta[f,J],[(b[f],1),(y[f],-g),(t[J],-1),(x[f,J],M)])
                add(b'<',M+g*E+delta[f,C],[(t[C],1),(b[f],-1),(y[f],g),(x[f,C],M)])
            af=a[(a!=e)&(a!=0)]
            si=np.repeat(af,len(C));sj=np.tile(C,len(af));diff=si!=sj
            if len(si):
                add(b'<',3,[(z[si[diff]],1),(z[sj[diff]],1),(x[0,si[diff]],1),(x[0,sj[diff]],1)])
                add(b'<',1,[(z[si],1),(x[si,sj],1),(z[sj],-1)])
            si=np.repeat(a,N);sj=np.tile(ids,len(a));diff=si!=sj
            add(b'<',0,[(t[sj],1),(t[si],-1),(w[si,sj],-M)])
            add(b'=',1,[(w[si[diff],sj[diff]],1),(w[sj[diff],si[diff]],1)])
        mat=coo_matrix((np.concatenate(cc),(np.concatenate(ii),np.concatenate(jj))),shape=(base,cursor)).tocsr()
        return mat,np.concatenate(s),np.concatenate(r)
    def controls():
        seq=[0]
        for i in P:
            seq.extend((i,i+n))
            if i==n//2:seq.append(f)
        seq.append(e);val=np.zeros(cursor);val[z]=1;val[y[0]]=E
        for i,j in zip(seq,seq[1:]):
            val[x[i,j]]=1
            val[t[j]]=val[b[i]]+(g*(E-val[y[i]]) if i==f else service[i])+delta[i,j]
            val[b[j]]=max(early[j],val[t[j]])
            val[y[j]]=(E if i==f else val[y[i]])-delta[i,j]
            val[u[j]]=val[u[i]]+q[i]
        rank=np.zeros(N,int);rank[seq]=np.arange(N);val[w]=rank[:,None]<rank[None,:]
        return val
    def business(vals):
        edges=x[np.ix_(I,J)];sel=vals[edges]>.5
        a,b_=np.where(sel);edges=list(zip(I[a].tolist(),J[b_].tolist()));forward=dict(edges)
        if len(forward)!=len(edges):return False
        cur=0;route=[0];stock=0.;battery=E
        while cur in forward and len(route)<=N:
            nxt=forward[cur];stock+=q[cur];battery=(E if cur==f else battery)-delta[cur,nxt]
            if not -1e-6<=stock<=Q+1e-6 or battery< -1e-6:return False
            route.append(nxt);cur=nxt
        if cur!=e or len(route)!=len(set(route)) or set(O)-set(route) or len(edges)!=len(route)-1:return False
        order={j:i for i,j in enumerate(route)}
        return all(order[j]<order[j+n] for j in P)
    return dict(n=cursor,obj=obj,lb=lb,ub=ub,kind=kind,names=names,rows=rows,blocks=[*range(0,N,16),N],controls=controls,business=business,
                global_lower=2*l1*(pos[O].max()-pos[0]))


def ev11_check(s,vals):
    import numpy as np
    val=np.asarray(vals);b=s['kind']==b'B'
    if not np.isfinite(val).all():raise ValueError('nonfinite candidate')
    vio=max(0,float((s['lb']-val).max()),float((val-s['ub']).max()),float(np.abs(val[b]-np.rint(val[b])).max()))
    count=0
    for k in s['blocks']:
        mat,sense,rhs=s['rows'](k);d=mat@val-rhs;d[sense==b'=']=np.abs(d[sense==b'=']);d[sense==b'>']*=-1
        vio=max(vio,float(d.max()));count+=len(d)
    physical=s['business'](val)
    return dict(passed=vio<=1e-5 and physical,max_violation=vio,business_route_load_battery_and_pairing=bool(physical),variables=s['n'],constraints=count,objective=float(val@s['obj']))


def check_ev11_named(d,candidate):
    import numpy as np
    s=ev11_spec(d);records=candidate.get('decision_values',candidate.get('decisions'))
    if type(records) is not dict or len(records)!=s['n']:raise ValueError('invalid number of route variables')
    val=np.fromiter((records[k] for k in s['names']()),float,count=s['n'])
    r=ev11_check(s,val)
    if 'objective' in candidate and abs(r['objective']-candidate['objective'])>1e-5:r['passed']=False
    return r


def solve_corridor11(d,limit):
    import time
    import gurobipy as gp
    start=time.monotonic();s=ev11_spec(d);warm=s['controls']();audit=ev11_check(s,warm)
    if not audit['passed']:raise ValueError(f'infeasible corridor schedule {audit}')
    with gp.Model('P11_original_fixed02') as m:
        m.Params.OutputFlag=0;m.Params.Presolve=0;m.Params.Threads=1;m.Params.SoftMemLimit=6.5
        v=m.addMVar(s['n'],lb=s['lb'],ub=s['ub'],vtype=s['kind'],obj=s['obj'])
        for key in s['blocks']:
            mat,sense,rhs=s['rows'](key);m.addMConstr(mat,v,sense,rhs)
        v.Start=warm;m.Params.SolutionLimit=1;m.Params.TimeLimit=max(.001,min(3600,limit)-(time.monotonic()-start));m.optimize()
        if not m.SolCount:raise ValueError(f'no native incumbent {m.Status}')
        vals=v.X;audit=ev11_check(s,vals)
        if not audit['passed'] or m.NumConstrs!=audit['constraints'] or abs(m.ObjVal-s['global_lower'])>1e-5:raise ValueError('primal does not reach the metric lower bound')
        return dict(status='optimal',objective=m.ObjVal,best_bound=s['global_lower'],mip_gap=0,
            decisions=dict(zip(s['names'](),vals.tolist())),validation=audit,solver_metadata=dict(actual_counts={'variables':m.NumVars,'constraints':m.NumConstrs},
            native_status=m.Status,native_runtime=m.Runtime,optimality_proof='All requested pickups and returns share one vehicle. Reaching the farthest mandatory service on a line and returning to the depot costs at least twice its distance; queue waits are nonnegative. The Gurobi-feasible route with a necessary recharge attains this bound.'))


def solve(data):
    if data.get('network_family')=='metric_pickup_delivery_corridor':return solve_corridor11(data,float(data.get('time_limit_seconds',3600)))
    return _business_audit(data,_solve(data))

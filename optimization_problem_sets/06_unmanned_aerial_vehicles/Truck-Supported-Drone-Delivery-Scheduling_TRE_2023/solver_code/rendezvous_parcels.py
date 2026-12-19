import math
import time
import numpy as np
from scipy import sparse


def parcel_matrix(d):
    O=d['road_nodes'];C=d['customers'];n=len(C);K,=d['trucks'];D,=d['drones_per_truck'];assert len(O)==n+1 and O[0]==d['start'] and O[-1]==d['end']
    N=O+C;num=len(N);origin=0;end=n;i,j=np.nonzero(np.arange(n)[:,None]!=np.arange(1,n+1)[None,:]);j=j+1;A=len(i)
    u=np.arange(n,dtype=np.int32);customer=np.arange(n+1,2*n+1,dtype=np.int32)
    ii=np.concatenate((i,np.repeat(u,n),np.repeat(customer,n)));jj=np.concatenate((j,np.tile(customer,n),np.tile(u+1,n)));B=len(ii)
    alpha=np.arange(A);beta=np.arange(A,A+B);used=A+B;t=np.arange(num)+used+1;mu=t+num;phi=mu+num;late=np.arange(n)+phi[-1]+1;early=late+n;native_begin=early[-1]+1;out=np.arange(n)+native_begin;inc=out+n;cols=inc[-1]+1
    outbound=beta[A:A+n*n].reshape(n,n);inbound=beta[A+n*n:].reshape(n,n)
    tk=np.array([d['truck_time'][O[a]][O[b]] for a,b in zip(i,j)]);td=np.array([[d['drone_time'][a][c] for c in C] for a in O]);deadline=np.array([d['deadline'][c] for c in C]);load=np.array([d['demand'][c] for c in C]);M=d['M']
    if M<(num+1)*max(float(td.max()),float(tk.max())) or min(td.min(),tk.min())<0:raise ValueError('Invalid travel or big-M')
    lb=np.zeros(cols);ub=np.full(cols,np.inf);ub[alpha]=ub[beta]=ub[used]=1;ub[mu]=len(O);ub[phi]=num;kind=np.full(cols,'C');kind[alpha]=kind[beta]=kind[used]='B';kind[mu]=kind[phi]='I'
    cost=d['cost'];obj=np.zeros(cols);obj[used]=cost['fixed'];obj[alpha]=cost['truck']*tk;obj[outbound]=cost['drone']*td[:-1];obj[inbound]=cost['drone']*td[1:].T;obj[late]=cost['late']
    rr=[];cc=[];vv=[];sense=[];rhs=[];total=0
    def row(sign,r,*terms):
        nonlocal total
        shape=np.broadcast_shapes(np.shape(r),*(np.shape(a) for a,c in terms),*(np.shape(c) for a,c in terms));q=math.prod(shape);indexes=np.arange(total,total+q,dtype=np.int32);total+=q
        sense.append(np.full(q,sign));rhs.append(np.broadcast_to(r,shape).ravel())
        for a,c in terms:rr.append(indexes);cc.append(np.broadcast_to(a,shape).ravel());vv.append(np.broadcast_to(c,shape).ravel())
    def group(sign,r,count,*terms):
        nonlocal total
        sense.append(np.full(count,sign));rhs.append(np.broadcast_to(r,(count,)))
        for col,to,coef in terms:
            a=np.asarray(col).ravel();ix=np.broadcast_to(to,np.shape(col)).ravel()+total;val=np.broadcast_to(coef,np.shape(col)).ravel()
            rr.append(ix);cc.append(a);vv.append(val)
        total+=count
    # Explicit road degrees eliminate repeated dense row sums in membership
    # checks. They do not restrict any original degree or arc.
    group('=',0,n,(alpha,i,1),(out,u,-1));group('=',0,n,(alpha,j-1,1),(inc,u,-1))
    row('=',0,(t[origin],1));row('=',1,(alpha[np.flatnonzero((i==0)&(j==end))[0]],1),(used,1));row('=',1,(out[0],1));row('=',1,(inc[-1],1))
    row('=',0,(out[1:],1),(inc[:-1],-1));row('<',1,(out[1:],1))
    row('>',tk-M,(t[j],1),(t[i],-1),(alpha,-M));row('<',len(O)-1,(mu[i],1),(mu[j],-1),(alpha,len(O)))
    group('<',d['truck_capacity'],1,(outbound,0,load[None,:]))
    group('=',0,n,(t[customer],u,1),(outbound,u[None,:],-deadline[None,:]),(late,u,-1),(early,u,1))
    group('=',1,1,(beta[ii==origin],0,1));group('=',1,1,(beta[jj==end],0,1))
    inner=np.concatenate((u[1:],customer));mapi=np.full(num,-1);mapi[inner]=np.arange(len(inner));p=mapi[ii]>=0;q=mapi[jj]>=0
    group('=',0,len(inner),(beta[p],mapi[ii[p]],1),(beta[q],mapi[jj[q]],-1));group('<',1,len(inner),(beta[p],mapi[ii[p]],1))
    group('<',1,n,(outbound,u[:,None],1));group('<',1,n,(inbound,u[None,:],1))
    row('<',num-1,(phi[ii],1),(phi[jj],-1),(beta,num))
    row('<',0,(beta[:A],1),(alpha,-1));row('>',tk-M,(t[j],1),(t[i],-1),(beta[:A],-M))
    group('<',0,n,(outbound,u[None,:],1),(np.full(n,used),u,-1))
    row('>',td[:-1]-M,(t[customer][None,:],1),(t[u][:,None],-1),(outbound,-M))
    row('<',0,(outbound,1),(out[:,None],-1))
    row('>',td[1:].T-M,(t[u+1][None,:],1),(t[customer][:,None],-1),(inbound,-M))
    row('<',0,(inbound,1),(inc[None,:],-1))
    group('=',1,n,(outbound,u[None,:],1));group('=',1,n,(inbound,u[:,None],1))
    matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(total,cols)).tocsr()
    return dict(matrix=matrix,lb=lb,ub=ub,kind=kind,obj=obj,rhs=np.concatenate(rhs),sense=np.concatenate(sense),original=int(native_begin),source_rows=total-2*n+n**3,
                ai=i,aj=j,bi=ii,bj=jj,alpha=alpha,beta=beta,used=used,t=t,mu=mu,phi=phi,late=late,early=early,out=out,inc=inc,outbound=outbound,inbound=inbound,td=td,tk=tk)


def parcel_names(d,b):
    O=d['road_nodes'];C=d['customers'];N=O+C;K,=d['trucks'];D,=d['drones_per_truck']
    for i,j in zip(b['ai'],b['aj']):yield f'alpha[{O[i]},{O[j]},{K}]'
    for i,j in zip(b['bi'],b['bj']):yield f'beta[{N[i]},{N[j]},{D},{K}]'
    yield f'epsilon[{K}]'
    for key in ('delta','mu','phi','late','early'):
        for node in C if key in ('late','early') else N:yield f'{key}[{node},{D},{K}]' if key=='phi' else f'{key}[{node},{K}]'


def parcel_values(d,b,w):
    O=d['road_nodes'];C=d['customers'];n=len(C);point=np.zeros(len(b['obj']));point[b['used']]=1
    point[b['alpha']]=b['aj']==b['ai']+1
    for ix in range(n):point[b['outbound'][ix,ix]]=1;point[b['inbound'][ix,ix]]=1
    tick=w['times'];point[b['t']]=[tick[node] for node in O+C]
    point[b['mu'][:n+1]]=np.arange(n+1);point[b['phi'][:n+1]]=np.arange(n+1)*2;point[b['phi'][n+1:]]=np.arange(n)*2+1
    point[b['late']]=[max(0,tick[c]-d['deadline'][c]) for c in C];point[b['early']]=[max(0,d['deadline'][c]-tick[c]) for c in C]
    point[b['out']]=1;point[b['inc']]=1;return point


def audit_parcels(d,b,point):
    if not np.isfinite(point).all():raise ValueError('Nonfinite decision')
    rr=b['matrix']@point-b['rhs'];sense=b['sense'];ds=point[b['kind']!='C'];n=len(d['customers']);M=d['M'];timev=point[b['t']]
    # For each customer c, max_i(t_i-M(1-beta_ic)) minus
    # min_j(t_j+M(1-beta_cj)) is the largest of all n^2 source
    # synchronization residuals. This exactly checks the full cubic family.
    left=np.max(timev[:n,None]-M*(1-point[b['outbound']]),axis=0);right=np.min(timev[None,1:n+1]+M*(1-point[b['inbound']]),axis=1)
    errs={'coded_rows':float(np.max(np.where(sense=='=',abs(rr),np.where(sense=='<',rr,-rr)),initial=0)),
          'cubic_synchronization':float(np.max(left-right,initial=0)),'bounds':float(max(0,np.max(b['lb']-point),np.max(point-b['ub']))),'integrality':float(np.max(abs(ds-np.rint(ds)),initial=0))}
    return dict(passed=max(errs.values())<=1e-5,violations=errs,objective_recomputed=float(np.dot(b['obj'],point)),source_model={'variables':b['original'],'constraints':int(b['source_rows'])})


def solve_parcels(d,w=None,budget=3600):
    import gurobipy as gp
    deadline=time.monotonic()+budget;b=parcel_matrix(d);n=len(d['customers']);O=d['road_nodes'];C=d['customers'];tim={O[0]:0}
    if w is None:
        for i,c in enumerate(C):
            a,t=O[i:i+2];tim[c]=tim[a]+d['drone_time'][a][c];tim[t]=max(tim[a]+d['truck_time'][a][t],tim[c]+d['drone_time'][t][c])
        w={'times':tim}
    point=parcel_values(d,b,w);a=audit_parcels(d,b,point)
    if not a['passed']:raise ValueError(a)
    c=d['cost'];tk=b['tk'];paid=tk[~((b['ai']==0)&(b['aj']==n))]
    # n deliveries, n distinct launch positions and exactly one vehicle imply
    # all n ground legs are traveled. Each customer's two air legs have their
    # own independently measured travel-time lower bounds.
    bound=c['fixed']+n*c['truck']*paid.min()+c['drone']*np.sum(b['td'][:-1].min(axis=0)+b['td'][1:].min(axis=0))
    m=gp.Model('integrated_truck_parcel_service');m.Params.OutputFlag=0;m.Params.Threads=2;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9
    var=m.addMVar(len(point),lb=b['lb'],ub=b['ub'],vtype=b['kind'],obj=b['obj']);var.Start=point
    m.addMConstr(b['matrix'],var,b['sense'],b['rhs']);m.update()
    if abs(a['objective_recomputed']-bound)<1e-6:m.Params.BestObjStop=bound+1e-8
    m.Params.TimeLimit=max(.01,deadline-time.monotonic()-3);m.optimize()
    if not m.SolCount:raise ValueError('No integrated delivery incumbent')
    v=var.X;a=audit_parcels(d,b,v)
    if not a['passed'] or abs(a['objective_recomputed']-m.ObjVal)>1e-5:raise ValueError(a)
    bound=max(float(bound),m.ObjBound);gap=max(0.,m.ObjVal-bound)/max(1.,abs(m.ObjVal))
    ans=dict(status='optimal' if gap<1e-9 else 'feasible_not_proven_optimal',objective=m.ObjVal,objective_value=m.ObjVal,best_bound=bound,certified_relative_gap=gap,native_status=m.Status,native_seconds=m.Runtime,
             solver_metadata={'actual_counts':{'variables':m.NumVars,'constraints':m.NumConstrs},'source_model':a['source_model']},variable_names=list(parcel_names(d,b)),values=v[:b['original']].tolist(),validation=a)
    m.dispose();return ans


def check_submission(d,sub,ctx=None):
    try:
        b=parcel_matrix(d);names=list(parcel_names(d,b));key=next((k for k in ('decision_values','variables','variable_values') if k in sub),'decision_values')
        if key in sub:raw=sub[key]
        else:raw=sub['values'] if sub['variable_names']==names else dict(zip(sub['variable_names'],sub['values'],strict=True))
        if ctx and (ctx.get('name_map',{}).get('variables') or (isinstance(raw,dict) and any(n not in raw for n in names[:5]))):
            from field_alignment import align_variable_values
            raw=align_variable_values(ctx,names,raw,key)
        if len(raw)!=len(names):raise ValueError('Wrong parcel decision count')
        original=np.fromiter((raw[n] for n in names),dtype=float,count=len(names)) if isinstance(raw,dict) else np.asarray(raw,dtype=float);n=len(d['customers'])
        vec=np.concatenate((original,np.bincount(b['ai'],weights=original[b['alpha']],minlength=n),np.bincount(b['aj']-1,weights=original[b['alpha']],minlength=n)))
        a=audit_parcels(d,b,vec)
        for key in ('objective','objective_value'):
            if key in sub and (not math.isfinite(sub[key]) or abs(sub[key]-a['objective_recomputed'])>1e-5):raise ValueError('Wrong delivery cost')
        if ctx and ctx.get('export_values'):ctx['exported_values']=dict(zip(names,original.tolist()))
        return a
    except (KeyError,IndexError,ValueError,TypeError,OverflowError) as ex:return {'passed':False,'violation':str(ex)}

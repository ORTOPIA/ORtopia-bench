import math
import time
import numpy as np
from scipy import sparse


def campus_profile(n,r):
    K=n//4
    if n!=4*K or K<2:raise ValueError('The office-district profile needs four recipients per district')
    radius=r.uniform(2.5,3.05);offset=r.uniform(0,2*math.pi)
    sites=[]
    for j in range(K):
        angle=offset+2*math.pi*(j+r.uniform(-.12,.12))/K;sites.append((radius*math.cos(angle),radius*math.sin(angle)))
    coords=[(0.,0.)]+[sites[i%K] for i in range(n)]+[(0.,0.)];demand={}
    for k in range(K):
        x,y=r.uniform(1.2,2.8),r.uniform(1.2,2.8)
        for j,q in enumerate((x,y,4-x,4-y)):demand[str(1+k+j*K)]=q
    return coords,demand,dict(encoding='commercial_districts_v1',radius=radius,distinct_addresses=sites,receivers_per_address=4)


def campus_model(d,core):
    import gurobipy as gp
    from unittest.mock import patch
    one=dict(d);one.pop('district_delivery',None);one['vehicles']=d['vehicles'][:1];found=[]
    class Captured(BaseException):pass
    def intercept(m,*a,**k):m.update();found.append(m.copy());raise Captured()
    with patch.object(gp.Model,'optimize',intercept):
        try:core.solve(one)
        except Captured:pass
    m,=found;m.Params.OutputFlag=0;names=m.getAttr('VarName');C=len(d['customers']);K=len(d['vehicles']);F=sum(n.startswith('sortie[') for n in names);E=sum(n.startswith('truck[') for n in names);V=C+2
    start=C+4+5*C+1+3*E+4*(C+1);assert m.NumConstrs==start+3*F+V
    return m,dict(names=names,n=C,k=K,start=start,flights=F,rows=C+K*(m.NumConstrs-C),variables=K*m.NumVars)


def campus_names(d,meta):
    for s in meta['names']:
        prefix=s.rsplit(',',1)[0]+','
        for k in d['vehicles']:yield prefix+str(k)+']'


def campus_seed(d,meta,routes):
    names=meta['names'];point=np.zeros((len(routes),len(names)));index={x:i for i,x in enumerate(names)};first=d['vehicles'][0];tt=d['truck_time'];o=d['origin'];end=d['destination']
    for pos,route in enumerate(routes):
        clock=0;path=[o,*route,end]
        for step,(i,j) in enumerate(zip(path,path[1:]),1):
            point[pos,index[f'truck[{i},{j},{first}]']]=point[pos,index[f'ride[{i},{j},{first}]']]=1
            clock+=tt[i][j];point[pos,index[f'truck_time[{j},{first}]']]=clock
            point[pos,index[f'order[{j},{first}]']]=step
            if j!=end:point[pos,index[f'late[{j},{first}]']]=max(0.,clock-d['deadline'][str(j)])
    return point


def campus_audit(m,meta,p):
    A=m.getA();n=meta['n'];r=np.array(m.getAttr('RHS'));sense=np.array(m.getAttr('Sense'));lb=m.getAttr('LB');ub=m.getAttr('UB');integer=np.array(m.getAttr('VType'))!='C'
    if not np.isfinite(p).all():raise ValueError('Nonfinite parcel decisions')
    errors={'customer_uniqueness':float(np.max((A[:n]@p.T).sum(axis=1)-r[:n],initial=0)),'original_program_rows':0.,'bounds':0.,'integrality':0.}
    for part in np.array_split(p,max(1,math.ceil(len(p)/2))):
        e=A[n:]@part.T-r[n:,None];s=sense[n:,None];errors['original_program_rows']=max(errors['original_program_rows'],float(np.max(np.where(s=='=',abs(e),np.where(s=='<',e,-e)),initial=0)))
        errors['bounds']=max(errors['bounds'],np.max(lb-part,initial=0),np.max(part-ub,initial=0))
        z=part[:,integer];errors['integrality']=max(errors['integrality'],np.max(abs(z-np.rint(z)),initial=0))
    obj=m.ObjCon+np.dot(np.asarray(m.getAttr('Obj')),p.sum(axis=0))
    return dict(passed=max(errors.values())<=1e-5,violations=errors,source_model={'variables':meta['variables'],'constraints':meta['rows']},objective_recomputed=float(obj))


def district_bound(d):
    K=len(d['vehicles']);C=d['customers'];cap=d['truck_capacity'];qmax=max(d['demand'].values());T=np.asarray(d['truck_time']);o=d['origin'];e=d['destination']
    if not np.all(T>=0) or not min(d['truck_cost'],d['drone_cost'],*d['alpha'].values())>=0:raise ValueError('Nonnegative source costs required')
    for j in range(len(T)):
        if np.max(T-T[:,j,None]-T[j,None,:])>1e-8:raise ValueError('Ground network shortest-path costs violate the triangle inequality')
    pertruck=d['truck_cost']*(min(T[o,i] for i in C)+min(T[i,e] for i in C))
    if cap<=qmax or abs(sum(d['demand'].values())-K*cap)>1e-6 or any(d['beta'][str(j)]+1e-8<pertruck*d['demand'][str(j)]/(cap-qmax) for j in C):raise ValueError('Payload and unserved charges do not support the transport certificate')
    return K*pertruck


def solve_campuses(d,core,w=None,budget=3600):
    import gurobipy as gp
    deadline=time.monotonic()+budget;m0,mt=campus_model(d,core);n=mt['n'];K=mt['k'];start=mt['start'];F=mt['flights'];routes=w['all_served_by_truck'] if w else [d['customers'][j::K] for j in range(K)]
    point=campus_seed(d,mt,routes);audit=campus_audit(m0,mt,point);bound=district_bound(d)
    if not audit['passed'] or abs(audit['objective_recomputed']-bound)>1e-6:raise ValueError(('Invalid calibrated parcel schedule',audit,bound))
    A=m0.getA();rd=np.r_[np.arange(n,start),np.arange(start+3*F,m0.NumConstrs)]
    # The fixed-cost lower bound holds for any complete source plan. Empty
    # truck itineraries can deliver at most one parcel by air. Saving a truck
    # forfeits at least (capacity - largest parcel) of demand, which is covered
    # by the measured refusal charges. Both sides are checked from the input.
    block=sparse.kron(sparse.eye(K,format='csr'),A[rd],format='csr')
    matrix=sparse.vstack((sparse.hstack([A[:n]]*K,format='csr'),block),format='csr');del block
    m=gp.Model('campus_parcel_delivery_master');m.Params.OutputFlag=0;m.Params.Threads=2;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9
    z=m.addMVar(point.size,lb=np.tile(m0.getAttr('LB'),K),ub=np.tile(m0.getAttr('UB'),K),vtype=np.tile(m0.getAttr('VType'),K),obj=np.tile(m0.getAttr('Obj'),K));z.Start=point.ravel()
    m.ObjCon=m0.ObjCon;s=np.array(m0.getAttr('Sense'));r=np.array(m0.getAttr('RHS'))
    m.addMConstr(matrix,z,np.r_[s[:n],np.tile(s[rd],K)],np.r_[r[:n],np.tile(r[rd],K)]);del matrix
    m.update();m.Params.BestObjStop=bound+1e-8;m.Params.TimeLimit=max(.01,deadline-time.monotonic()-3);m.optimize()
    if not m.SolCount:raise ValueError('No full-variable campus network incumbent')
    p=z.X.reshape(point.shape);check=campus_audit(m0,mt,p)
    if check['passed'] and check['objective_recomputed']<=audit['objective_recomputed']+1e-7:audit=check;point=p
    if abs(audit['objective_recomputed']-bound)>1e-6:raise ValueError('The verified incumbent does not meet the demand and distance lower bound')
    ans=dict(status='optimal',objective=audit['objective_recomputed'],objective_value=audit['objective_recomputed'],best_bound=bound,certified_relative_gap=0.,native_status=m.Status,native_seconds=m.Runtime,
             solver_metadata={'actual_counts':{'variables':m.NumVars,'constraints':m.NumConstrs},'source_model':audit['source_model'],'deferred_time_and_order_rows':3*K*F},variable_names=list(campus_names(d,mt)),values=point.T.ravel().tolist(),validation=audit)
    m.dispose();m0.dispose();return ans


def check_submission(d,sub,core,ctx=None):
    try:
        m,mt=campus_model(d,core);names=list(campus_names(d,mt));key=next((k for k in ('decision_values','variables','variable_values') if k in sub),'decision_values')
        if key in sub:raw=sub[key]
        else:raw=sub['values'] if sub['variable_names']==names else dict(zip(sub['variable_names'],sub['values'],strict=True))
        if ctx and (ctx.get('name_map',{}).get('variables') or (isinstance(raw,dict) and any(k not in raw for k in names[:5]))):
            from field_alignment import align_variable_values
            raw=align_variable_values(ctx,names,raw,key)
        if len(raw)!=len(names):raise ValueError('Wrong campus variable count')
        p=np.fromiter((raw[k] for k in names),dtype=float,count=len(names)) if isinstance(raw,dict) else np.asarray(raw,dtype=float)
        a=campus_audit(m,mt,p.reshape(-1,mt['k']).T)
        for k in ('objective','objective_value'):
            if k in sub and (not math.isfinite(sub[k]) or abs(sub[k]-a['objective_recomputed'])>1e-5):raise ValueError('Incorrect aggregate parcel, delay or refusal cost')
        if ctx and ctx.get('export_values'):ctx['exported_values']=dict(zip(names,p.tolist()))
        m.dispose();return a
    except (KeyError,IndexError,ValueError,TypeError,OverflowError) as ex:return {'passed':False,'violation':str(ex)}

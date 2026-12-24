"""Fleet and fast charger investment, with heterogeneous route-specific charging scenarios."""
import numpy as np
from scipy import sparse
from types import SimpleNamespace


def csc_model(env,A,cost,sense,rhs,types,ub=None,maximize=False,qobj=None,lb=None):
 return SimpleNamespace(A=A.tocsr(),c=np.array(cost,dtype=float),op=np.array(sense,dtype='S1'),b=np.array(rhs,dtype=float),typ=np.array(types,dtype='S1'),ub=ub,lb=lb,maximize=maximize,qobj=qobj,ObjCon=0.,Params=SimpleNamespace())


def catalogue(d,a):
    R,m=d['routes'],d['candidate_stops'];masks=np.arange(1,2**m,dtype='i4');selected=(masks[:,None]>>np.arange(m))&1
    # A route starts charged at its depot, traverses all m stops and returns.
    # Between any two recharge visits the cumulative driving energy must fit
    # the battery. All selected stops must fit the operating dwell budget.
    segments=np.cumsum(a['distance'],axis=1);prior=np.zeros((R,len(masks)));maxgap=np.zeros_like(prior)
    for j in range(m):
        choose=selected[:,j].astype(bool);current=segments[:,j,None];maxgap[:,choose]=np.maximum(maxgap[:,choose],current-prior[:,choose]);prior[:,choose]=current
    maxgap=np.maximum(maxgap,segments[:,-1,None]-prior)
    rr=[];bb=[];cc=[];mm=[]
    for b in range(2):
        for c in range(2):
            times=a['load_factor'][a['sites'],b,c]*a['head_min'][:,None];dwell=times@selected.T
            r,p=np.nonzero((maxgap<=a['range'][:,b,c,None])&(dwell<=a['dwell_limit'][:,None]))
            rr.append(r.astype('i4'));bb.append(np.full(len(r),b,'i1'));cc.append(np.full(len(r),c,'i1'));mm.append(masks[p])
    return tuple(np.concatenate(items) for items in (rr,bb,cc,mm))


def matrix(d,a):
    R,m,N,D=(d[q] for q in ('routes','candidate_stops','stops','depots'));J=N+D;site=a['sites'];dep=a['depot'];r,b,c,mask=catalogue(d,a);P=len(r);route=np.arange(R,dtype='i4');station=np.arange(J,dtype='i4');k=np.arange(2,dtype='i4');old=a['old_plugs'];new=old.sum(axis=1)==0;Nr=new.sum();Tcount=2*J+int((~new).sum());den=a['point_limit'].sum();upper=np.ceil(a['demand'][:,None]/a['seats']).astype('i4');vals=(a['load_factor'][site]).transpose(0,1,3,2);local=np.arange(R*m*2,dtype='i4').reshape(R,m,2)
    size=0;lbs=[];ubs=[];objs=[];types=[];I={}
    def var(key,shape,lo,hi,cost=0.,kind=b'C'):
        nonlocal size
        n=int(np.prod(shape));idx=np.arange(size,size+n,dtype='i4').reshape(shape);size+=n;I[key]=idx
        lbs.append(np.broadcast_to(lo,idx.shape).ravel());ubs.append(np.broadcast_to(hi,idx.shape).ravel());objs.append(np.broadcast_to(cost,idx.shape).ravel());types.append(np.full(n,kind));return idx
    pattern=var('pattern',P,0,1,kind=b'B');fleet=var('fleet',(R,2,2),0,upper[:,:,None],kind=b'I');use=var('use',(R,2,2),0,1,kind=b'B');global_c=var('technology',(2,2),0,1,kind=b'B');on=var('on',R,0,1,kind=b'B');diesel=var('diesel',R,0,a['old_diesel'],-a['diesel_seats'][0]/a['demand'],b'I');flow=var('flow',R,0,a['demand'],1)
    y=var('stop',(R,m,2,2),0,1,kind=b'B');both=var('both',(R,m,2),0,1,kind=b'B');ct=var('delay',(R,m,2),0,vals.max(axis=3),kind=b'I');need=var('required',(R,m,2),0,vals.max(axis=3),kind=b'I');which=var('minbranch',(R,m,2),0,1,kind=b'B')
    max_new=a['point_limit'][:,None]-old;max_new[N:]=new[N:,None]
    plugs=var('plugs',(J,2),0,max_new,-1/(J*2),b'I');points=var('points',(J,2),0,max_new,-1/den,b'I');openj=var('open',J,0,new,kind=b'B');supply=var('substation',(J,2),0,1,-1/Tcount-new[:,None]/(J*Tcount),b'B')
    oldsite,oldc=np.nonzero(old[:N]);short=var('old_threshold',len(oldsite),0,1,kind=b'B');newdep=np.flatnonzero(new[N:]);dep_used=var('depot_use',len(newdep),0,1,kind=b'B')
    mat=[];sense=[];rhs=[]
    def block(n,sgn,limit,*terms):
        rr=[];cc=[];vv=[]
        for i,j,v in terms:
            x,y,z=np.broadcast_arrays(i,j,v);rr.append(x.ravel());cc.append(y.ravel());vv.append(z.ravel())
        q=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(n,size)).tocsr();q.eliminate_zeros();mat.append(q);sense.append(np.full(n,sgn));rhs.append(np.broadcast_to(limit,(n,)))
    G=np.arange(R*4,dtype='i4').reshape(R,2,2);slots=np.arange(R*m*4,dtype='i4').reshape(R,m,2,2);tech=np.arange(4,dtype='i4').reshape(2,2);u=np.arange(P,dtype='i4');sr=np.arange(J*2,dtype='i4').reshape(J,2)
    block(1,b'<',d['capital_budget'],(0,fleet,a['bus_capital'][None,:,None]),(0,points,a['point_capital']),(0,openj,a['site_capital']),(0,supply,a['substation_cost'][0]+new[:,None]*a['link_cost']))
    block(1,b'<',d['operating_headroom'],(0,openj,a['site_operation']),(0,points,a['point_operation']))
    block(J,b'<',a['old_supply']-old@a['power'],(station[:,None],plugs,a['power']),(station[:,None],supply,-a['new_supply']))
    block(4,b'<',0,(tech,global_c,1),(tech[None,:,:],use,-1));block(4,b'<',0,(tech,global_c,-R),(tech[None,:,:],use,1));block(2,b'<',1,(k[:,None],global_c,1))
    block(J,b'<',a['point_limit']-old.sum(axis=1),(station[:,None],points,1));block(G.size,b'<',0,(G,use,1),(G,fleet,-1));block(G.size,b'<',0,(G,fleet,1),(G,use,-upper[:,:,None]));block(G.size,b'<',0,(G,use,1),(G[r,b,c],pattern,-1))
    block(R,b'<',0,(route,on,1),(route[:,None,None],use,-1));block(R,b'<',0,(route,on,-2),(route[:,None,None],use,1))
    for target,coeff in ((a['demand'],a['seats']),(a['cycle'],a['head_max'][:,None]*np.ones((R,2)))):
        physical=(coeff[None,:,None] if coeff.ndim==1 else coeff[:,:,None]);cv=a['diesel_seats'][0] if coeff.ndim==1 else a['head_max']
        block(R,b'<',0,(route,on,target),(route,diesel,-cv),(route[:,None,None],fleet,-physical))
    block(R,b'<',0,(route,on,-a['cycle']),(route,diesel,a['head_min']),(route[:,None,None],fleet,a['head_min'][:,None,None]))
    block(R,b'<',0,(route,flow,1),(route[:,None,None],fleet,-a['seats'][None,:,None]));block(R,b'<',0,(route,flow,1),(route,on,-a['demand']))
    # All chosen scenario stops are forced by (44) as l_s=|S_s|; (43)
    # limits their sum at each physical route/bus/plug stop to one.
    terms=[]
    for j in range(m):
        keep=(mask&(1<<j))>0;terms.append((slots[r[keep],j,b[keep],c[keep]],pattern[keep],-1))
    block(slots.size,b'=',0,(slots,y,1),*terms)
    # Stop time maximum for the two eligible bus types (38)–(42).
    for bus in range(2):block(local.size,b'<',0,(local,both,1),(local,y[:,:,bus,:],-1))
    block(local.size,b'<',1,(local,y[:,:,0,:],1),(local,y[:,:,1,:],1),(local,both,-1))
    block(local.size,b'=',0,(local,ct,1),(local,y[:,:,0,:],-vals[:,:,:,0]),(local,y[:,:,1,:],-vals[:,:,:,1]),(local,both,vals.min(axis=3)))
    # Exact minimum of the integer charge-time requirement and actual buses.
    fleets=(fleet[:,None,0,:],fleet[:,None,1,:]);ma=upper.sum(axis=1)[:,None,None];mb=vals.max(axis=3)
    block(local.size,b'<',0,(local,need,1),(local,ct,-1));block(local.size,b'<',0,(local,need,1),*((local,f,-1) for f in fleets))
    block(local.size,b'<',0,(local,need,-1),(local,ct,1),(local,which,-mb));block(local.size,b'<',np.broadcast_to(ma,local.shape).ravel(),(local,need,-1),(local,which,ma),*((local,f,1) for f in fleets))
    # Site charging plug count is max(0,total requirement - old devices).
    row=np.arange(2*N,dtype='i4').reshape(N,2);at=row[site];block(2*N,b'<',old[:N].ravel(),(row,plugs[:N],-1),(at,need,1))
    nonold=(old[:N]==0);ids=np.full((N,2),-1,dtype='i4');ids[nonold]=np.arange(nonold.sum());rr=ids[site];have=rr>=0
    block(int(nonold.sum()),b'=',0,(ids[nonold],plugs[:N][nonold],1),(rr[have],need[have],-1))
    ix=np.arange(len(oldsite),dtype='i4');oi=np.full((N,2),-1,dtype='i4');oi[oldsite,oldc]=ix;oreg=oi[site];oldhits=oreg>=0;oc=old[oldsite,oldc];cap=a['point_limit'][oldsite]
    block(len(ix),b'<',0,(ix,plugs[oldsite,oldc],1),(ix,short,-cap));block(len(ix),b'<',0,(ix,plugs[oldsite,oldc],1),(oreg[oldhits],need[oldhits],-1),(ix,short,oc))
    block(2*N,b'<',0,(row,plugs[:N],1),(row,points[:N],-1));non=np.flatnonzero(new);rn=np.arange(len(non),dtype='i4')
    block(len(non),b'<',0,(rn,openj[non],1),(rn[:,None],points[non],-1));block(len(non),b'<',0,(rn,openj[non],-a['point_limit'][non]),(rn[:,None],points[non],1))
    di=np.full(D,-1,dtype='i4');di[newdep]=np.arange(len(newdep));pr=di[dep];u=pr>=0;ri=np.arange(len(newdep),dtype='i4');coverage=np.bincount(dep,minlength=D)
    block(len(ri),b'<',0,(ri,dep_used,1),(pr[u],on[u],-1));block(len(ri),b'<',0,(ri,dep_used,-coverage[newdep]),(pr[u],on[u],1))
    rd=np.arange(2*len(ri),dtype='i4').reshape(-1,2)
    for facility in (plugs,points):block(rd.size,b'<',0,(rd,dep_used[:,None],1),(rd,facility[N+newdep],-1))
    linear=(sparse.vstack(mat,format='csr'),np.concatenate(objs),np.concatenate(sense),np.concatenate(rhs),np.concatenate(types));return linear,np.concatenate(lbs),np.concatenate(ubs),I


def build(env,d,a):
    args,lo,hi,I=matrix(d,a);model=csc_model(env,*args,lb=lo,ub=hi,maximize=True);model.Params.Method=1;model.Params.NodeMethod=1;return model,None,lambda x:dict(primal=x)


def verify(d,a,s):
    args,lo,hi,I=matrix(d,a);A,c,senses,rhs,kinds=args;x=np.asarray(s['primal']);bad=dict(passed=False,objective=0.)
    if x.shape!=c.shape or not np.isfinite(x).all():return bad
    e=A@x-rhs;integer=kinds!=b'C';maxerr=max(0.,(lo-x).max(),(x-hi).max(),np.where(senses==b'=',abs(e),e).max(),abs(x[integer]-np.rint(x[integer])).max());R,m,N,D=(d[k] for k in ('routes','candidate_stops','stops','depots'));J=N+D
    def get(key):return x[I[key]]
    r,b,plug,mask=catalogue(d,a);z=get('pattern');keep=z>.5;site=a['sites'];active=np.zeros((R,m,2,2),dtype='i1')
    for h in range(m):
        selected=keep&((mask&(1<<h))>0);np.add.at(active,(r[selected],h,b[selected],plug[selected]),1)
    counts=get('fleet').sum(axis=1);ctime=(active*a['load_factor'][site]).max(axis=2);demand=np.minimum(ctime,counts[:,None,:]);want=np.zeros((N,2));np.add.at(want,site,demand)
    maxerr=max(maxerr,abs(active-get('stop')).max(),abs(ctime-get('delay')).max(),abs(demand-get('required')).max(),abs(np.maximum(0,want-a['old_plugs'][:N])-get('plugs')[:N]).max())
    old=a['old_plugs'];new=old.sum(axis=1)==0;stations=J*2+int((~new).sum());cap=(get('fleet')*a['bus_capital'][None,:,None]).sum()+(get('points')*a['point_capital']).sum()+get('open')@a['site_capital']+(get('substation')*(a['substation_cost'][0]+new[:,None]*a['link_cost'])).sum();ope=get('open')@a['site_operation']+(get('points')*a['point_operation']).sum()
    objective=get('flow').sum()-(get('diesel')*a['diesel_seats'][0]/a['demand']).sum()-get('plugs').sum()/(2*J)-get('points').sum()/a['point_limit'].sum()-get('substation').sum()/stations-get('substation')[new].sum()/(J*stations)
    return dict(passed=bool(maxerr<=2e-5),objective=float(objective),max_violation=float(maxerr),capital_cost=float(cap),operating_cost=float(ope+a['baseline_operation'].sum()),active_routes=int(np.rint(get('on').sum())))

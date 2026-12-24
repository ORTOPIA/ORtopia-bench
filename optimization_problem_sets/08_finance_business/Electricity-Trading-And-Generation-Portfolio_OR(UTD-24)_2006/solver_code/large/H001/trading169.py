"""Single-scenario integrated traded positions, generation commitments, and daily loss limits."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    T,J=d['periods'],d['segments'];s,t=np.triu_indices(T)
    mean=np.column_stack([a['spot'][:,e::2].mean(axis=1) for e in (0,1)])
    markup=a['pp']-mean[t]
    return dict(two_sided_contract_opportunities=bool(markup.min()<0<markup.max() and a['holdings'].min()>0),
                intra_period_price_shocks=bool(np.max(np.ptp(a['spot'],axis=1))>35),
                independent_physical_commitments=bool(np.all(a['minimum']>0) and np.max(a['minup'])>1 and np.max(a['mindown'])>1),
                three_fuel_technologies=bool(len(np.unique(a['kind']))==3),real_forward_liquidity=bool(0<d['liquidity']<1),
                changing_physical_availability=bool(np.any(~(a['available']&a['forced']))))


def underlyings(d,a):
    J=d['segments'];hours=a['hours'][a['peak']]
    sale=a['spot']*hours
    coal=(a['kind']==1)*a['slope'];nuc=(a['kind']==2)*a['slope']
    thermal=a['coalprice'][:,None]*coal+a['nucprice'][:,None]*nuc
    fixed=(a['coalprice']*a['intercept'][a['kind']==1].sum()+a['nucprice']*a['intercept'][a['kind']==2].sum())
    generation=sale[:,:,None]-thermal[:,None,:]
    constant=(d['regulated']-a['spot'])*a['demand']*hours-fixed[:,None]
    return sale,generation,constant


def build(env,d,a):
    T,J,m=d['periods'],d['segments'],d['units'];days=J//2;trade,delivery=np.triu_indices(T);N=len(trade)
    tri=np.full((T,T),-1,dtype='i4');tri[trade,delivery]=np.arange(N,dtype='i4')
    obj=[];lb=[];ub=[];kind=[];rows=[];cols=[];coeff=[];rhs=[];sense=[];nvar=0;nrows=0
    def var(shape,lo=0.,hi=np.inf,k=b'C',price=0.):
        nonlocal nvar
        size=int(np.prod(shape));idx=np.arange(nvar,nvar+size,dtype='i4').reshape(shape);nvar+=size
        for dest,src in ((lb,lo),(ub,hi),(obj,price)):dest.append(np.broadcast_to(src,shape).ravel())
        kind.append(np.full(size,k));return idx
    def lines(shape,s,b):
        nonlocal nrows
        size=int(np.prod(shape));idx=np.arange(nrows,nrows+size,dtype='i4').reshape(shape);nrows+=size
        rhs.append(np.broadcast_to(b,shape).ravel());sense.append(np.full(size,s));return idx
    def put(rr,cc,v=1.):
        rr,cc=np.broadcast_arrays(rr,cc);rows.append(rr.ravel().astype('i4',copy=False));cols.append(cc.ravel().astype('i4',copy=False));coeff.append(np.broadcast_to(v,cc.shape).ravel())
    F=var((N,2,2),hi=a['tradelimit']);Y=var((N,2,2),hi=a['holdlimit']);gas=var(N)
    gen=var((T,J,m));on=var((T,J,m),hi=a['available']&a['forced'],k=b'B')
    gascost=var(T);daycost=var(T,lo=-np.inf);profit=var((T,days),lo=-d['loss_limit'],price=1.)
    primary=trade==0;prev=tri[trade[~primary]-1,delivery[~primary]];right=np.zeros((N,2,2));right[primary]=a['holdings'][delivery[primary]]
    rr=lines((N,2,2),b'=',right);put(rr,Y);put(rr,F,-1.);put(rr[~primary],Y[prev],-1.)
    bound=np.zeros((T,2,2));bound[0]=d['liquidity']*a['holdings'].sum(axis=0)
    rr=lines((T,2,2),b'<',bound);put(rr[trade],F);put(rr[trade[~primary]],Y[prev],-d['liquidity'])
    rid=lines(T,b'=',J*a['intercept'][a['kind']==0].sum()-a['gasinitial']);put(rid[delivery],gas)
    gasunit=a['kind']==0;put(rid[:,None,None],gen[:,:,gasunit],-a['slope'][gasunit])
    rr=lines(T,b'=',0.);put(rr,gascost);put(rr[delivery],gas,-a['pg'])
    rr=lines(T,b'=',0.);put(rr,daycost);put(rr,gascost,-1./days)
    signed=np.array([1.,-1.])
    put(rr[delivery,None,None],F,-a['pp'][:,:,None]*a['hours'][None,:,None]*signed)
    sale,margin,const=underlyings(d,a)
    rr=lines((T,days),b'=',const.reshape(T,days,2).sum(axis=2));put(rr,profit);put(rr,daycost[:,None])
    segments=np.repeat(rr,2,axis=1)
    put(segments[:,:,None],gen,-margin)
    terminal=Y[tri[np.arange(T),np.arange(T)]]
    for j in (0,1):
        put(rr[:,:,None],terminal[:,None,j,:],-sale[:,j::2,None]*signed)
    rr=lines(T,b'>',a['required']);put(rr[:,None],profit)
    for orientation,boundval in ((b'>',a['minimum']),(b'<',a['capacity'])):
        rr=lines((T,J,m),orientation,0.);put(rr,gen);put(rr,on,-boundval)
    for dt,length in ((1,a['minup']),(-1,a['mindown'])):
        for lag in range(1,int(length.max())):
            units=np.flatnonzero(length>lag);q=on[:,:J-lag,units];future=on[:,lag:,units]
            b=np.zeros(q.shape) if dt==1 else np.ones(q.shape)
            b[:,0,:]+=dt*a['initially'][:,units]
            rr=lines(q.shape,b'<',b);put(rr,q,dt);put(rr,future,-dt)
            if J-lag>1:put(rr[:,1:,:],on[:,:J-lag-1,units],-dt)
    matrix=sparse.coo_matrix((np.concatenate(coeff),(np.concatenate(rows),np.concatenate(cols))),shape=(nrows,nvar)).tocsc()
    del rows,cols,coeff
    model=csc_model(env,matrix,np.concatenate(obj),np.concatenate(sense),np.concatenate(rhs),np.concatenate(kind),
                    lb=np.concatenate(lb),ub=np.concatenate(ub),maximize=True)
    model.Params.Method=1;model.Params.NodeMethod=1
    def read(raw):return dict(forward=raw[F],gas=raw[gas],generation=raw[gen],on=raw[on])
    return model,None,read


def verify(d,a,s):
    T,J,m=d['periods'],d['segments'],d['units'];days=J//2;trade,delivery=np.triu_indices(T)
    F=s['forward'];FG=s['gas'];G=s['generation'];on=s['on'];tol=1.e-5
    if not all(np.isfinite(v).all() for v in (F,FG,G,on)):return dict(passed=False,objective=0.)
    ok=np.max(np.abs(on-np.rint(on)))<=tol and np.all(on>=-tol) and np.all(on<=(a['available']&a['forced'])+tol)
    ok &= np.all(G>=a['minimum']*on-tol) and np.all(G<=a['capacity']*on+tol)
    ok &= np.all(F>=-tol) and np.all(F<=a['tradelimit']+tol) and np.all(FG>=-tol)
    positions=a['holdings'].copy();ZP=np.zeros(T);ZG=np.zeros(T);gas=a['gasinitial'].copy()
    for tau in range(T):
        rows=trade==tau;t=delivery[rows];f=F[rows]
        ok &= np.all(f.sum(axis=0)<=d['liquidity']*positions[t].sum(axis=0)+tol)
        positions[t]+=f;ok &= np.all(positions[t]<=a['holdlimit'][rows]+tol)
        ZP[t]+=days*np.sum((f[:,:,0]-f[:,:,1])*a['hours']*a['pp'][rows],axis=1)
        ZG[t]+=FG[rows]*a['pg'][rows];gas[t]+=FG[rows]
    for lag in range(1,max(a['minup'].max(),a['mindown'].max())):
        previous=np.concatenate([a['initially'][:,None,:],on[:,:-1]],axis=1)[:,:J-lag]
        delta=on[:,:J-lag]-previous
        ok &= np.all(delta[:,:,a['minup']>lag]<=on[:,lag:,a['minup']>lag]+tol)
        ok &= np.all(-delta[:,:,a['mindown']>lag]<=1-on[:,lag:,a['mindown']>lag]+tol)
    fuel=[]
    for k in range(3):
        units=a['kind']==k;fuel.append((a['intercept'][units]+G[:,:,units]*a['slope'][units]).sum(axis=2))
    ok &= np.max(np.abs(gas-fuel[0].sum(axis=1)))<max(tol,1.e-7*np.max(gas))
    net=positions[:,:,0]-positions[:,:,1]
    spot=a['demand']-G.sum(axis=2)-net[:,a['peak']]
    charge=ZG[:,None]/J+a['coalprice'][:,None]*fuel[1]+a['nucprice'][:,None]*fuel[2]
    p=((a['demand']*d['regulated']-spot*a['spot'])*a['hours'][a['peak']]-charge).reshape(T,days,2).sum(axis=2)-ZP[:,None]/days
    ok &= p.min()>=-d['loss_limit']-tol and np.all(p.sum(axis=1)>=a['required']-tol)
    return dict(passed=bool(ok),objective=float(p.sum()),worst_day=float(p.min()),minimum_period_profit=float(p.sum(axis=1).min()))

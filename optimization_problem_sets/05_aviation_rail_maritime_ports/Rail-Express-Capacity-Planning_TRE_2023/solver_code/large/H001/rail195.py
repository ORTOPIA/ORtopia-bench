"""Two-stage rail freight reservations with multiple intermediate unloading stations."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    o=a['origin'];t=a['end'];S=d['stations'];D=a['demand'];i,j=np.triu_indices(len(o),1)
    crossed=((o[i]<o[j])&(o[j]<t[i])&(t[i]<t[j]))|((o[j]<o[i])&(o[i]<t[j])&(t[j]<t[i]))
    checks=dict(overlapping_non_nested_trips=bool(np.any(crossed)),intermediate_unloading=bool(np.any(t<S-1)),
                prices_favor_different_trains=bool(len(np.unique(np.argmin(a['tariff'],axis=0)))>1))
    if len(D)>3:
        base=d['k1']*d['c1']+a['spare'].sum(axis=1)
        checks.update(distinct_scenarios=bool(len(np.unique(D,axis=0))==len(D)),
                      no_upgrade_cannot_meet_demand=bool(np.all(base<D.sum(axis=1))),
                      many_shared_configurations=(d['coaches']+1)**d['k2']*2**d['k3']>1_000_000,
                      handling_can_bind=bool(np.all([np.any(D[:,(o==s)|(t==s)].sum(axis=1)>a['handling'][:,s].min()) for s in range(S)])))
    return checks


def layouts(d,a):
    W,N=a['demand'].shape;K,S=a['handling'].shape;R=d['k2'];F=d['k3']
    idx=np.arange(2*R+F,2*R+F+W*(K+1)*N,dtype='i4').reshape(W,K+1,N)
    return np.arange(R),R+np.arange(R),2*R+np.arange(F),idx[:,:K],idx[:,K]


def build(env,d,a):
    alpha,mu,beta,x,overflow=layouts(d,a);W,K,N=x.shape;S=d['stations'];B=d['k1'];R=d['k2'];F=d['k3'];total=overflow[-1,-1]+1
    matrices=[];rhs=[];sense=[];o=a['origin'];t=a['end']
    def block(shape,kind,b,terms):
        n=int(np.prod(shape));rows,cols,vs=[],[],[]
        for r,c,coef in terms:
            rr,cc,v=np.broadcast_arrays(r,c,coef)
            rows.append(rr.ravel());cols.append(cc.ravel());vs.append(v.ravel())
        matrices.append(sparse.coo_matrix((np.concatenate(vs),(np.concatenate(rows),np.concatenate(cols))),shape=(n,total)).tocsr())
        rhs.append(np.broadcast_to(b,shape).ravel());sense.append(np.full(n,kind))
    rc=np.arange(R);block((R,),b'<',0,[(rc,mu,1),(rc,alpha,-1)])
    block((R,),b'<',0,[(rc,alpha,1),(rc,mu,-d['coaches'])])
    row=np.arange(W*N,dtype='i4').reshape(W,N)
    block((W,N),b'=',a['demand'],[(row[:,None,:],x,1),(row,overflow,1)])
    row=np.arange(W*B,dtype='i4').reshape(W,B)
    block((W,B),b'<',d['c1'],[(row[:,:,None],x[:,:B],1)])
    row=np.arange(W*R,dtype='i4').reshape(W,R)
    block((W,R),b'<',a['spare'],[(row[:,:,None],x[:,B:B+R],1),(row,mu,a['spare']),(row,alpha,-d['c2'])])
    row=np.arange(W*F,dtype='i4').reshape(W,F)
    for s in range(S-1):
        mid=np.flatnonzero((o<=s)&(s<t))
        block((W,F),b'<',0,[(row[:,:,None],x[:,B+R:,:][:,:,mid],1),(row,beta,-d['c3'])])
    row=np.arange(W*K,dtype='i4').reshape(W,K)
    for s in range(S):
        handling=np.flatnonzero((o==s)|(t==s))
        block((W,K),b'<',a['handling'][:,s],[(row[:,:,None],x[:,:,handling],1)])
    prob=a['weights']/a['weights'].sum();c=np.zeros(total);c[alpha]=-a['coach_cost'];c[beta]=-a['train_cost']
    c[x]=prob[:,None,None]*(a['revenue']-a['tariff']);c[overflow]=-prob[:,None]*a['penalty']
    vt=np.full(total,b'I');vt[mu]=vt[beta]=b'B'
    model=csc_model(env,sparse.vstack(matrices),c,np.concatenate(sense),np.concatenate(rhs),vt,maximize=True)
    model.Params.Method=1;model.Params.NodeMethod=1
    def read(raw):
        return {key:np.rint(raw[ids]).astype('i4') for key,ids in zip(('coaches','reserved','freight','shipped','overflow'),(alpha,mu,beta,x,overflow))}
    return model,None,read


def verify(d,a,s):
    gg=s['shipped'];over=s['overflow'];v,mu,beta=s['coaches'],s['reserved'],s['freight'];b=d['k1'];r=d['k2']
    ok=all(np.isfinite(z).all() and np.all(z==np.rint(z)) and np.min(z)>=0 for z in (v,mu,beta,gg,over))
    ok=ok and max(mu.max(),beta.max())<=1 and np.all((mu<=v)&(v<=d['coaches']*mu))
    ok=ok and np.array_equal(gg.sum(axis=1)+over,a['demand'])
    loads=gg.sum(axis=2)
    ok=ok and np.all(loads[:,:b]<=d['c1']) and np.all(loads[:,b:b+r]<=a['spare']*(1-mu)+d['c2']*v)
    onboard=np.zeros(loads.shape,dtype='i8')
    for station in range(d['stations']):
        ins=gg[:,:,a['origin']==station].sum(axis=2);outs=gg[:,:,a['end']==station].sum(axis=2)
        onboard+=ins-outs
        ok=ok and np.all(onboard>=0) and np.all(ins+outs<=a['handling'][:,station]) and np.all(onboard[:,b+r:]<=d['c3']*beta)
    ok=ok and np.all(onboard==0)
    receipts=np.einsum('wki,ki->w',gg,a['revenue']-a['tariff'])-over@a['penalty']
    objective=a['weights']@receipts/a['weights'].sum()-a['coach_cost']@v-a['train_cost']@beta
    return dict(passed=bool(ok),objective=float(objective))

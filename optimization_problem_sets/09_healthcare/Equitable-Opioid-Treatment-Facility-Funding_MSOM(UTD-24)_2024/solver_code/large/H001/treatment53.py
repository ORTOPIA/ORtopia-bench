"""P0053. Full county-period facility/funding McCormick model, (27)-(29)."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    return dict(independent_county_funding_profiles=len(np.unique(a['high'][:4].T,axis=0))==d['counties'],
                independent_county_costs=len(np.unique(a['pop']))==d['counties'],
                common_budget_scarce=bool(np.all(a['budget']<a['high'].sum(1)) and np.all(a['budget']>a['low'].sum(1))),
                cuts_link_periods=bool(np.all(a['high'][:-1]-a['low'][1:]>d['drop'])),
                facility_expansion_permitted=bool(np.all(a['n']<d['cap'])),
                valid_physical_initial_state=bool(np.all(a['initial']>0) and np.all(a['rates']>0) and d['delta']>0),
                no_daily_contract_allocation=not any(k in a for k in ('payment','schedule','distribution','basis','start')))


def dynamics(d,a):
    alpha,eps,delta,beta,gamma,phi,sigma,zeta,mu=a['rates']
    return np.eye(6)+d['delta']*np.array([[-alpha,eps,0,0,delta,0],[alpha,-(eps+gamma+beta),0,0,0,0],
        [0,beta,-phi,0,0,0],[0,gamma,phi,-zeta-mu,sigma,0],[0,0,0,zeta,-delta-sigma,0],[0,0,0,mu,0,0]])


def build(env,d,a):
    C,T,N=d['counties'],d['periods'],d['cap'];K=N.bit_length();l=1./N
    shape=dict(x=(C,),z=(C,),bit=(C,K),product=(C,K),fund=(T,C),rate=(T,C),state=(T,6),excess=(1,))
    ix={};v=0
    for key,arr in shape.items():
        n=int(np.prod(arr));ix[key]=np.arange(v,v+n,dtype='int32').reshape(arr);v+=n
    x,z,bit,prod,b,r,state,h=ix.values();lo=np.zeros(v);up=np.full(v,np.inf);type_=np.full(v,b'C',dtype='S1');c=np.zeros(v)
    lo[x]=a['n'];up[x]=N;lo[z]=l;up[z]=1;up[bit]=1;up[prod]=1;type_[bit]=b'B'
    lo[b]=a['low'];up[b]=a['high'];lo[r]=d['rmin'];lo[state[0]]=up[state[0]]=a['initial']
    c[x]=d['lambda_pr']*a['prescription']+d['lambda_SVI']*a['svi'];c[b]=d['lambda_Pop']*a['pop']
    c[state[:,3]]=d['lambda_A'];c[state[-1,5]]=d['lambda_D'];c[h]=d['lambda_inf']
    blocks=[];rhs=[];senses=[]
    def row(rows,sense,limit,*terms):
        rr=[];cc=[];xx=[]
        for i,k,vv in terms:
            i,k,vv=np.broadcast_arrays(i,k,vv);rr.append(i.ravel());cc.append(k.ravel());xx.append(vv.ravel())
        A=sparse.coo_matrix((np.concatenate(xx),(np.concatenate(rr),np.concatenate(cc))),shape=(rows.size,v)).tocsr()
        blocks.append(A);rhs.append(np.broadcast_to(limit,rows.shape).ravel());senses.append(np.full(rows.size,sense,dtype='S1'))
    I=np.arange(C,dtype='int32');R=np.arange(C*K,dtype='int32').reshape(C,K);unit=2**np.arange(K)
    row(np.arange(1),b'<',N,(np.zeros_like(I),x,1),(np.array([0]),h,-1))
    row(I,b'=',0,(I,x,1),(I[:,None],bit,-unit))
    row(I,b'=',1,(I[:,None],prod,unit))
    row(R,b'>',0,(R,prod,1),(R,bit,-l));row(R,b'<',0,(R,prod,1),(R,bit,-1))
    row(R,b'>',-1,(R,prod,1),(R,z[:,None],-1),(R,bit,-1))
    row(R,b'<',-l,(R,prod,1),(R,z[:,None],-1),(R,bit,-l))
    J=np.arange(T,dtype='int32');R=np.arange(T*C,dtype='int32').reshape(T,C)
    row(J,b'<',a['budget'],(J[:,None],b,1))
    for sense,zcoef,bcoef in ((b'>',a['low'],l),(b'>',a['high'],1.),(b'<',a['high'],l),(b'<',a['low'],1.)):
        row(R,sense,-zcoef*bcoef,(R,r,1),(R,z[None,:],-zcoef),(R,b,-bcoef))
    row(R[:-1],b'<',d['drop'],(R[:-1],b[:-1],1),(R[:-1],b[1:],-1))
    mat=dynamics(d,a);time=np.arange(T-1,dtype='int32')
    for j in range(6):
        cols=np.flatnonzero(mat[j])
        parts=[(time,state[1:,j],1),(time[:,None],state[:-1,cols],-mat[j,cols])]
        if j in (3,4):
            sign=(1 if j==3 else -1)*d['delta']/d['mat']
            parts.extend([(time[:,None],b[:-1],sign),(time[:,None],r[:-1],-sign*a['n'])])
        row(time,b'=',0,*parts)
    A=sparse.vstack(blocks,format='csr');del blocks
    m=csc_model(env,A,c,np.concatenate(senses),np.concatenate(rhs),type_,lb=lo,ub=up)
    return m,None,lambda sol:{k:sol[j] for k,j in ix.items()}


def verify(d,a,s):
    C,T,N=d['counties'],d['periods'],d['cap'];K=N.bit_length()
    shapes={'x':(C,),'z':(C,),'bit':(C,K),'product':(C,K),'fund':(T,C),'rate':(T,C),'state':(T,6),'excess':(1,)}
    if any(k not in s or np.shape(s[k])!=i or not np.isfinite(s[k]).all() for k,i in shapes.items()):return dict(passed=False)
    x,z,bit,pr,b,r,state,h=[np.asarray(s[k]) for k in shapes];l=1/N;low=a['low'];high=a['high']
    worst=0.
    def violation(*terms):
        nonlocal worst
        for y in terms:worst=max(worst,float(np.max(y,initial=0)))
    violation(a['n']-x,x-N,abs(x-np.rint(x)),abs(x-bit@(2**np.arange(K))),abs(bit-np.rint(bit)),-bit,bit-1,
              abs(pr-bit*z[:,None]),abs(z-1/x),-h,x.sum()-N-h)
    violation(low-b,b-high,b.sum(1)-a['budget'],b[:-1]-b[1:]-d['drop'],d['rmin']-r)
    violation(low*z+l*b-l*low-r,high*z+b-high-r,r-high*z-l*b+l*high,r-b-low*z+low)
    alpha,eps,delta,beta,gamma,phi,sigma,zeta,mu=a['rates']
    S,P,I,A,R,D=state[:-1].T
    tx=(b[:-1].sum(1)-r[:-1]@a['n'])/d['mat']
    change=np.column_stack((eps*P+delta*R-alpha*S,alpha*S-(eps+gamma+beta)*P,beta*P-phi*I,
                            gamma*P+sigma*R+phi*I-(zeta+mu)*A-tx,zeta*A+tx-(delta+sigma)*R,mu*A))
    violation(-state,abs(state[0]-a['initial']),abs(np.diff(state,axis=0)-d['delta']*change))
    objective=float(d['lambda_D']*state[-1,5]+d['lambda_A']*state[:,3].sum()+d['lambda_pr']*(a['prescription']@x)+
                    d['lambda_SVI']*(a['svi']@x)+d['lambda_Pop']*(a['pop']@b.sum(0))+d['lambda_inf']*h[0])
    return dict(passed=worst<=8e-5,max_violation=worst,objective=objective,new_facilities=int(np.rint(x-a['n']).sum()),
                total_funded=float(b.sum()),actual_product_relaxation_max=float(np.max(abs(r-b*z))))

"""P0201. Deterministic nodal line switching, paper Appendix A.1, (12a–o)."""
import numpy as np
from scipy import sparse
from types import SimpleNamespace


def csc_model(env,A,cost,sense,rhs,types,ub=None,maximize=False,qobj=None,lb=None):
 return SimpleNamespace(A=A.tocsr(),c=np.array(cost,dtype=float),op=np.array(sense,dtype='S1'),b=np.array(rhs,dtype=float),typ=np.array(types,dtype='S1'),ub=ub,lb=lb,maximize=maximize,qobj=qobj,ObjCon=0.,Params=SimpleNamespace())


def build(env,d,a):
    n,e,g=d['buses'],d['lines'],d['generators'];u,v=a['edges'].T
    ends=np.cumsum([0,n,n,g,e,e,e])
    ids={k:np.arange(ends[j],ends[j+1],dtype='int32') for j,k in enumerate(('angle','shed','gen','flow','closed','overload'))}
    theta,shed,gen,flow,closed,over=ids.values();columns=ends[-1]
    upper=np.full(columns,np.inf);lower=np.zeros(columns);types=np.full(columns,b'C',dtype='S1');cost=np.zeros(columns)
    lower[theta]=d['theta_min'];upper[theta]=d['theta_max'];lower[flow]=-np.inf
    lower[gen]=a['pmin'];upper[gen]=a['pmax'];upper[closed]=1;upper[over]=1;types[closed]=b'B';types[over]=b'B'
    cost[shed]=d['shed_price'];cost[gen]=a['price'];pieces=[];rvalues=[];senses=[]
    def rows(size,sense,rhs,*terms):
        rr=[];cc=[];xx=[]
        for r,c,x in terms:
            r,c,x=np.broadcast_arrays(r,c,x);rr.append(r);cc.append(c);xx.append(x)
        mat=sparse.coo_matrix((np.concatenate(xx),(np.concatenate(rr),np.concatenate(cc))),shape=(size,columns)).tocsr()
        pieces.append(mat);rvalues.append(np.broadcast_to(rhs,(size,)));senses.append(np.full(size,sense,dtype='S1'))
    E=np.arange(e,dtype='int32');G=np.arange(g,dtype='int32');N=np.arange(n,dtype='int32')
    rows(n,b'=',a['demand'],(u,flow,1),(v,flow,-1),(a['bus'],gen,1),(N,shed,1))
    rows(e,b'<',0,(E,flow,1),(E,closed,-a['positive']))
    rows(e,b'<',0,(E,flow,-1),(E,closed,-a['negative']))
    rows(e,b'<',a['available'],(E,closed,1))
    b=a['susceptance'];M=np.abs(b*(d['theta_max']-d['theta_min']));relax=M*(2-a['available'])
    for sign in (1,-1):
        rows(e,b'<',relax,(E,theta[u],sign*b),(E,theta[v],-sign*b),(E,flow,-sign),(E,closed,M))
    rows(g,b'<',a['parent']+a['up'],(G,gen,1))
    rows(g,b'>',a['parent']-a['down'],(G,gen,1))
    delta=a['emergency']-a['nominal']
    for sign in (1,-1):
        rows(e,b'<',a['nominal'],(E,flow,sign),(E,over,-delta))
    A=sparse.vstack(pieces,format='csr');del pieces
    model=csc_model(env,A,cost,np.concatenate(senses),np.concatenate(rvalues),types,lb=lower,ub=upper)
    return model,None,lambda x:{k:x[ix] for k,ix in ids.items()}


def verify(d,a,s):
    n,g,e=d['buses'],d['generators'],d['lines']
    keys=('angle','shed','gen','flow','closed','overload')
    if any(k not in s or np.shape(s[k])!=(size,) or not np.isfinite(s[k]).all() for k,size in zip(keys,(n,n,g,e,e,e))):return dict(passed=False)
    t,y,p,f,z,o=(np.asarray(s[k]) for k in keys);u,v=a['edges'].T
    tol=6e-5
    if any(np.any((x< -tol)|(x>1+tol)|(abs(x-np.rint(x))>1e-5)) for x in (z,o)):return dict(passed=False)
    net=np.bincount(u,weights=f,minlength=n)-np.bincount(v,weights=f,minlength=n)
    generated=np.bincount(a['bus'],weights=p,minlength=n)
    dc=a['susceptance']*(t[u]-t[v])-f;M=np.abs(a['susceptance']*(d['theta_max']-d['theta_min']))
    violations=[d['theta_min']-t,t-d['theta_max'],-y,abs(net+generated+y-a['demand']),
                p-a['pmax'],a['pmin']-p,p-a['parent']-a['up'],a['parent']-p-a['down'],
                f-a['positive']*z,-f-a['negative']*z,z-a['available'],abs(dc)-M*(2-z-a['available']),
                abs(f)-a['nominal']-(a['emergency']-a['nominal'])*o]
    worst=max(float(np.max(v,initial=0)) for v in violations)
    return dict(passed=worst<=tol,max_violation=worst,objective=float(a['price']@p+d['shed_price']*y.sum()),
                lines_closed=int(np.rint(z).sum()),nominal_violations=int(np.count_nonzero(abs(f)>a['nominal']+tol)))

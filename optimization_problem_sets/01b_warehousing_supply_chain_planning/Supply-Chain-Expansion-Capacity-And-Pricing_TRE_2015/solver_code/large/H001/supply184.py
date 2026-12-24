"""P0184. Dynamic location, pricing, manufacturing, distribution and investment."""
import numpy as np
from scipy import sparse
from types import SimpleNamespace


def csc_model(env,A,cost,sense,rhs,types,ub=None,maximize=False,qobj=None,lb=None):
 return SimpleNamespace(A=A.tocsr(),c=np.array(cost,dtype=float),op=np.array(sense,dtype='S1'),b=np.array(rhs,dtype=float),typ=np.array(types,dtype='S1'),ub=ub,lb=lb,maximize=maximize,qobj=qobj,ObjCon=0.,Params=SimpleNamespace())


def dimensions(d):
    return tuple(d[k] for k in ('plants','warehouses','customers','products','processes','options','prices','years','subperiods'))


def build(env,d,a):
    P,W,C,M,O,E,L,T,N=dimensions(d);F=T*N;year=np.arange(F)//N
    wi,wj=np.where(~np.eye(W,dtype=bool));J=len(wi)
    shapes=dict(X=(T,P),Y=(T,W),Z=(T,P,E,O),D=(F,M,L),Q=(F,P,M),H=(F,W,M),PW=(F,P,W,M),
                WW=(F,J,M),WC=(F,W,C,M),G=(T,P,O),U=(F,C,M,L),Nc=(T,),cash=(T+1,))
    ids={};size=0
    for k,shape in shapes.items():
        n=int(np.prod(shape));ids[k]=np.arange(size,size+n,dtype='int32').reshape(shape);size+=n
    X,Y,Z,D,Q,H,PW,WW,WC,G,U,Nc,cash=ids.values()
    c=np.zeros(size);vt=np.full(size,b'C',dtype='S1');ub=np.full(size,np.inf)
    for v in (X,Y,Z,D):ub[v]=1;vt[v]=b'B'
    c[X]=-a['CU_plant'];c[Y]=-a['CU_wh'];c[Z]=-np.flip(np.cumsum(np.flip(a['CC'],axis=0),axis=0),axis=0)
    c[D]=a['PR']*a['Dem'].sum(1);c[U]=-a['PR'][:,None,:,:]-a['SC'][None,:,:,None]
    c[Q]=-a['MC'].sum(1);c[H]=-a['HC']
    c[PW]=-a['TC_pw']-a['HC'][None,:,:]/(2*a['f_pw'][:,:,None]);c[WW]=-a['TC_ww'][wi,wj]-a['HC'][wj]/(2*a['f_ww'][wi,wj,None])
    c[WC]=-a['TC_wc'];c[cash[-1]]=a['IR'][-1]
    pieces=[];senses=[];rhss=[]
    def row(ix,sense,b,*terms):
        count=ix.size;rs=[];cols=[];vals=[]
        for r,k,v in terms:
            r,k,v=np.broadcast_arrays(r,k,v);rs.append(r.ravel());cols.append(k.ravel());vals.append(v.ravel())
        A=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rs),np.concatenate(cols))),shape=(count,size)).tocsr()
        pieces.append(A);rhss.append(np.broadcast_to(b,ix.shape).ravel());senses.append(np.full(count,sense,dtype='S1'))
    def idx(shape):return np.arange(int(np.prod(shape)),dtype='int32').reshape(shape)
    R=idx(Q.shape);row(R,b'=',0,(R,Q,1),(R[:,:,None,:],PW,-1))
    R=idx(H.shape);rhs=np.zeros(R.shape);rhs[0]=a['H0']
    row(R,b'=',rhs,(R,H,1),(R[1:],H[:-1],-1),(R[:,None,:,:],PW,-1),(R[:,wj,:],WW,-1),(R[:,wi,:],WW,1),(R[:,:,None,:],WC,1))
    R=idx(PW.shape[:-1]);row(R,b'<',0,(R[:,:,:,None],PW,a['c_F']),(R,Y[year,None,:],-a['UF_p'][None,:,None]))
    R=idx(WW.shape[:-1]);row(R,b'<',0,(R[:,:,None],WW,a['c_F']),(R,Y[year[:,None],wj],-a['UF_w'][wi]))
    R=idx(WC.shape[:-1]);row(R,b'<',a['UF_w'][None,:,None],(R[:,:,:,None],WC,a['c_F']))
    R=idx(D.shape[:-1]);row(R,b'=',1,(R[:,:,None],D,1))
    R=idx(U.shape);row(R,b'<',0,(R,U,1),(R,D[:,None,:,:],-a['Dem']))
    R=idx(U.shape[:-1]);row(R,b'=',0,(R[:,None,:,:],WC,1),(R[:,:,:,None],U,1),(R[:,:,:,None],D[:,None,:,:],-a['Dem']))
    for cells,initial in ((X,a['X0']),(Y,a['Y0'])):
        R=idx(cells.shape);bound=np.zeros(R.shape);bound[0]=initial
        row(R,b'>',bound,(R,cells,1),(R[1:],cells[:-1],-1))
    R=idx((F,W));row(R,b'<',0,(R[:,:,None],H,a['c_SW']),(R[:,None,:,None],PW,a['c_SW']/a['f_pw'][:,:,None]),
                      (R[:,wj,None],WW,a['c_SW']/a['f_ww'][wi,wj,None]),(R,Y[year],-a['SW']))
    row(R,b'<',0,(R[:,:,None,None],WC,a['c_OW']),(R[:,wi,None],WW,a['c_OW']),(R,Y[year],-a['OW']))
    R=idx((T,P,O));row(R,b'<',0,(R[:,:,None,:],Z,1),(R,X[:,:,None],-1))
    # First differences give exactly the paper's cumulative sum of additions.
    row(R,b'=',0,(R,G,1),(R[1:],G[:-1],-1),(R[:,:,None,:],Z,-a['K']))
    R=idx((F,P,O));row(R,b'<',0,(R[:,:,:,None],Q[:,:,None,:],a['c_M']),(R,G[year],-a['Umax']))
    R=idx((T,P));row(R,b'<',0,(R[:,:,None],G,a['c_Cap']),(R,X,-a['Capmax']))
    R=idx((T,));rhs=np.zeros(T);rhs[0]=-a['X0']@a['CO_plant'][0]-a['Y0']@a['CO_wh'][0]
    row(R,b'=',rhs,(R,Nc,1),(R[:,None],X,-a['CO_plant']),(R[1:,None],X[:-1],a['CO_plant'][1:]),
        (R[:,None],Y,-a['CO_wh']),(R[1:,None],Y[:-1],a['CO_wh'][1:]),(R[:,None,None,None],Z,-a['CA']))
    R=idx((T+1,));row(R,b'=',np.r_[a['B'],0.],(R,cash,1),(R[:-1],Nc,1),(R[1:],cash[:-1],-a['IR'][:-1]))
    A=sparse.vstack(pieces,format='csr');del pieces
    m=csc_model(env,A,c,np.concatenate(senses),np.concatenate(rhss),vt,ub=ub,maximize=True)
    return m,None,lambda values:{k:values[ix] for k,ix in ids.items()}


def verify(d,a,s):
    P,W,C,M,O,E,L,T,N=dimensions(d);F=T*N;year=np.arange(F)//N
    wi,wj=np.where(~np.eye(W,dtype=bool));J=len(wi)
    shapes=dict(X=(T,P),Y=(T,W),Z=(T,P,E,O),D=(F,M,L),Q=(F,P,M),H=(F,W,M),PW=(F,P,W,M),
                WW=(F,J,M),WC=(F,W,C,M),G=(T,P,O),U=(F,C,M,L),Nc=(T,),cash=(T+1,))
    if any(k not in s or s[k].shape!=v or not np.isfinite(s[k]).all() for k,v in shapes.items()):return dict(passed=False)
    X,Y,Z,D,Q,H,pw,ww,wc,G,U,Nc,cash=[np.asarray(s[k]) for k in shapes]
    bad=0.;tol=8e-5
    def violation(*items):
        nonlocal bad
        for mat in items:bad=max(bad,float(np.max(mat,initial=0)))
    for k in shapes:violation(-s[k])
    for b in (X,Y,Z,D):violation(b-1,abs(b-np.rint(b)))
    for cells,start in ((X,a['X0']),(Y,a['Y0'])):violation(start-cells[0],cells[:-1]-cells[1:])
    violation(abs(Q-pw.sum(2)),abs(D.sum(2)-1),U-a['Dem']*D[:,None,:,:],
              abs(wc.sum(1)+U.sum(3)-(a['Dem']*D[:,None,:,:]).sum(3)))
    violation(pw@a['c_F']-Y[year,None,:]*a['UF_p'][None,:,None],
              ww@a['c_F']-Y[year[:,None],wj]*a['UF_w'][wi],
              wc@a['c_F']-a['UF_w'][None,:,None])
    inflow=s['PW'].sum(1);outflow=wc.sum(2);pipeline=(pw/a['f_pw'][None,:,:,None]).sum(1)
    for w in range(W):
        incoming=wj==w;leaving=wi==w
        inflow[:,w]+=ww[:,incoming,:].sum(1);outflow[:,w]+=ww[:,leaving,:].sum(1)
        pipeline[:,w]+=(ww[:,incoming,:]/a['f_ww'][wi[incoming],w][None,:,None]).sum(1)
    beginning=np.concatenate([a['H0'][None,:,:],H[:-1]],axis=0)
    violation(abs(beginning+inflow-H-outflow),(H+pipeline)@a['c_SW']-Y[year]*a['SW'],
              outflow@a['c_OW']-Y[year]*a['OW'])
    total=np.cumsum((Z*a['K']).sum(2),axis=0)
    violation(Z.sum(2)-X[:,:,None],abs(total-G),Q@a['c_M'].T-G[year]*a['Umax'],G@a['c_Cap']-X*a['Capmax'])
    newx=np.diff(np.vstack([a['X0'],X]),axis=0);newy=np.diff(np.vstack([a['Y0'],Y]),axis=0)
    expense=(newx*a['CO_plant']).sum(1)+(newy*a['CO_wh']).sum(1)+(Z*a['CA']).sum((1,2,3))
    violation(abs(Nc-expense),abs(cash[:-1]+Nc-a['B']-np.r_[0.,cash[:T-1]*a['IR'][:T-1]]),abs(cash[-1]-cash[-2]*a['IR'][T-1]))
    sales=float(((a['Dem']*D[:,None,:,:]-U)*a['PR'][:,None,:,:]).sum())
    costs=(float((Q*a['MC'].sum(1)).sum())+float(((H+.5*pipeline)*a['HC']).sum())+float((U.sum(3)*a['SC']).sum())+
           float((pw*a['TC_pw']).sum())+float((ww*a['TC_ww'][wi,wj]).sum())+float((wc*a['TC_wc']).sum())+
           float((np.cumsum(Z,axis=0)*a['CC']).sum())+float((X*a['CU_plant']).sum())+float((Y*a['CU_wh']).sum()))
    obj=sales-costs+float(cash[-1]*a['IR'][T])
    return dict(passed=bad<=tol,objective=obj,max_violation=bad,fulfilled_revenue=sales,terminal_cash=float(cash[-1]),
                installed_options=int(np.rint(Z).sum()),used_customer_arcs=int(np.count_nonzero(wc>tol)),
                end_of_year_stock=float(H[N-1::N].sum()),unmet_quantity=float(U.sum()))

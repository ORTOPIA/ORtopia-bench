import water208
import numpy as np
from scipy.optimize import linprog
from scipy import sparse

def init(data,arrays):
    global a,d,m,n,J,R,K,T,tar,fix,curve,c,pump,h0,U,D,lp,hi,pp,pmin,Ed,E,V,P,alpha,L,Q,ppts,s,b,htmin,htmax,ini,area,h_t_max,h_t_min,hdmax,draincap,loadcap,ii,jj,eye,idx
    d,a=data,arrays
    assert d['case']=='H001' and d['problem']=='P0208'
    m,n=d['junctions'],d['periods'];J=d['junctions'];R=d['reservoirs'];K=d['tanks'];T=d['periods']
    tar=a['tariff'];fix=a['fixed_cost'];curve=a['curve'];c=a['intercept'];pump=a['pumps'];h0=a['reservoir_heads'][pump[:,0]-J,:T]
    U=np.sqrt((h0+c[:,None]-a['low_head'][pump[:,1],None])/curve[:,None])
    D=a['demand'].sum(axis=0)
    lp=a['low_head'];hi=a['high_head']
    pp=a['min_flow'][:,None]+(a['max_flow']-a['min_flow'])[:,None]*a['pump_fractions']
    U=((h0[:,None,:]+c[:,None,None]+curve[:,None,None]*pp[:,:,None]**2-lp[pump[:,1],None,None])/(2*curve[:,None,None]*pp[:,:,None])).min(axis=1)
    pmin=a['min_flow']
    Ed=a['pipes'];E=len(Ed);V=len(a['valves']);P=len(pump);alpha=d['alpha']
    L=(a['length']*a['resistance']);Q=a['pipe_max'];ppts=Q[:,None]*a['pipe_fractions']
    s=L[:,None]*alpha*ppts[:,1:]**(alpha-1)
    b=(alpha-1)*L[:,None]*ppts[:,1:]**alpha
    def cap(loss):return np.minimum(Q[:len(loss)],((loss[:,None]+b[:len(loss)])/s[:len(loss)]).min(axis=1))
    def tankcap(loss):return np.minimum(Q[-K:],((loss[:,None]+b[-K:])/s[-K:]).min(axis=1))
    htmin=a["low_head"][-K:];htmax=a["high_head"][-K:];ini=a['initial_head'];area=a['area']
    h_t_max=np.zeros((K,T+1));h_t_min=h_t_max.copy();h_t_max[:,0]=ini;h_t_min[:,0]=ini
    hdmax=float(max((h0+c[:,None]).max(),ini.max()))
    for i in range(T):
        h_t_max[:,i+1]=np.minimum(htmax,h_t_max[:,i]+tankcap(hdmax-h_t_max[:,i])/area)
        h_t_min[:,i+1]=np.maximum(htmin,h_t_min[:,i]-tankcap(h_t_min[:,i]-lp[Ed[-K:,0]])/area)
    loadcap=np.array([tankcap(hdmax-hh) for hh in h_t_min[:,:-1].T]).T
    draincap=np.array([tankcap(hh-lp[Ed[-K:,0]]) for hh in h_t_max[:,:-1].T]).T
    
    assert np.all(s[-K:]*area[:,None]>1)
    assert np.all(h_t_min>=lp[Ed[-K:,0],None])
    assert np.all(h_t_max<hdmax)
    assert np.all(h_t_min<=h_t_max)
    assert len(np.unique(a['valves']))==len(a['valves'])*2
    assert np.all(a['demand']>0.) and np.all(pump[::2,0]==pump[1::2,0])
    assert np.array_equal(pump[::2,0],np.arange(J,J+R))
    assert np.all(Ed[-K:,1]==np.arange(J+R,J+R+K))
    ii,jj=Ed.T
    eye=np.arange(J);idx=pump[:,1]
    U=upperflow()+1.e-6
    assert np.all(U>=pmin[:,None])
    
def upperflow():
    loc=pump[:,1]; inc=np.r_[Ed[:,0],Ed[:-K,1]];out=np.r_[Ed[:,1],Ed[:-K,0]];ids=np.r_[np.arange(E),np.arange(E-K)]
    gate=a["valves"];U2=U.copy()
    for i,v in enumerate(loc):
        touched=(gate==v).any(axis=1)
        neigh=np.unique(gate[touched].ravel())
        lo=np.zeros(T)
        def available(v,h):
            mask=inc==v; eid=ids[mask];adj=out[mask]
            delta=h-lp[adj,None]
            flux=np.maximum(0.,np.minimum(Q[eid,None],((delta[:,None,:]+b[eid,:,None])/s[eid,:,None]).min(axis=1)))
            flux[delta<-1e-7]=0
            return a['demand'][v]+flux.sum(axis=0)
        for _ in range(32):
            q=(lo+U2[i])/2
            h=h0[i]+c[i]+curve[i]*(pp[i,:,None]**2-2*pp[i,:,None]*q).min(axis=0)
            supply=available(v,h)
            for w in neigh:
                if w!=v:supply+=np.where(h>=lp[w]-1.e-7,available(w,h),0.)
            accept=supply>=q-1.e-7
            lo[accept]=q[accept];U2[i,~accept]=q[~accept]
    return U2
from scipy.sparse import coo_matrix,diags
from scipy.sparse.linalg import spsolve

def residual(H,t,HT,on,e=.0,grad=False):
    rid=np.nonzero(on)[0];m=idx[rid]
    Hs=np.r_[H,h0[::2,t],HT]
    dh=Hs[ii]-Hs[jj]
    adj=(dh*dh+e**2)**((1/alpha-1)/2)/L**(1/alpha)
    fq=dh*adj
    lift=c[rid]+h0[rid,t]-H[m]
    pumpflow=np.sqrt(np.maximum(1.e-6,lift)/curve[rid])
    net=np.bincount(ii,fq,minlength=J)-np.bincount(jj,fq,minlength=J)[:J]+a["demand"][:,t]
    net[m]-=pumpflow
    if not grad:return net,fq
    g=adj*(1/alpha+(1-1/alpha)*e**2/(dh*dh+e**2))
    g2=.5/np.sqrt(curve[rid]*np.maximum(1.e-6,lift))
    diag=np.bincount(ii,g,minlength=J)+np.bincount(jj,g,minlength=J)[:J]
    diag[m]+=g2
    gd=coo_matrix((np.r_[diag,-g[:-K],-g[:-K]],(np.r_[eye,ii[:-K],jj[:-K]],np.r_[eye,jj[:-K],ii[:-K]])),shape=(J,J)).tocsc()
    pp=np.zeros(P);pp[rid]=pumpflow
    return net,fq,pp,gd
def hydro(H,t,HT,on):
    for e,tol in [(0.1,.01),(.0005,5.e-4),(1.e-5,3.e-5),(1.e-7,2.e-6)]:
        for k in range(40):
            net,fq,pp,gd=residual(H,t,HT,on,e,True)
            if abs(net).max()<=tol:break
            de=spsolve(gd,net)
            g=np.linalg.norm(net)
            for v in range(12):
                HH=H-de*2**(-v)
                if np.linalg.norm(residual(HH,t,HT,on,e)[0])<g:break
            H=HH
        else:
            if abs(net).max()>1.e-5:raise ValueError('fail',t,abs(net).max())
    return H,fq,pp
def execute(On):
    HS=np.zeros((J+R+K,T+1));f=np.zeros((E+V+P,T));HS[-K:,0]=ini;HS[J:J+R]=a["reservoir_heads"]
    H=np.full(J,89.)
    for t in range(T):
        H,fq,pp=hydro(H,t,HS[-K:,t],On[:,t])
        HS[:J,t]=H;HS[-K:,t+1]=HS[-K:,t]+fq[-K:]/area
        f[:E,t]=fq;f[-P:,t]=pp
    HS[:J,T]=H
    return dict(head=HS,flow=f,direction=(f>0).astype('i1'),valve=np.zeros((V,T),dtype='i1'),tank_flow=-f[E-K:E])
def start_on(night=31,day=22):
    order=tar[:,0]+fix[:,0]/12
    low=order.reshape(R,2).argmin(axis=1)+np.arange(R)*2
    other=(low^1);other=other[order[other].argsort()]
    ids=np.r_[low,other]
    out=np.zeros((P,T),bool)
    out[ids[:day]]=True
    for t in range(T):
        if not 7<=t%24<=20:out[ids[:night],t]=True
    return out

def dispatch(t,HT,active,trial,pq,Phi,opts=None):
    # fixed hydraulic segments, fixed tank heads
    h=np.arange(J);ht=np.arange(K)+J
    f=np.arange(E)+J+K
    ip=np.flatnonzero(active);q=np.arange(len(ip))+f[-1]+1
    obj=np.zeros(q[-1]+1);obj[q]=tar[ip,t];obj[f[-K:]]=-Phi
    cl=np.zeros_like(obj);cu=np.zeros_like(obj)
    cl[h]=lp[:J];cu[h]=hi[:J]
    cl[ht]=HT;cu[ht]=HT
    terms=[]
    def add(rhs,*args):
        rhs=np.array(rhs).flatten()
        cols=np.column_stack([ids for ids,coef in args])
        vals=np.column_stack([np.broadcast_to(coef,ids.shape) for ids,coef in args])
        mat=sparse.csr_matrix((vals.ravel(),cols.ravel(),np.arange(len(rhs)+1)*vals.shape[1]),shape=(len(rhs),len(obj)))
        terms.append((mat,rhs))
    rows=np.r_[Ed[:,0],Ed[:-K,1],pump[ip,1]]
    cols=np.r_[f,f[:-K],q]
    vals=np.r_[np.ones(f.size),-np.ones(f[:-K].size+q.size)]
    mass=sparse.csr_matrix((vals,(rows,cols)),shape=(J,len(obj)))
    pflow=pq[ip]
    ix=np.clip((pflow[:,None]>pp[ip]).sum(axis=1)-1,0,len(pp[0])-2)
    x0,x1=pp[ip,ix],pp[ip,ix+1]
    cl[q]=x0;cu[q]=x1;loc=h[pump[ip,1]]
    for x in [x0,x1]:
        add(c[ip]+h0[ip,t]+curve[ip]*x*x,(loc,1.),(q,2*curve[ip]*x))
    add(-(c[ip]+h0[ip,t]+curve[ip]*x0*x1),(loc,-1.),(q,-curve[ip]*(x0+x1)))
    pu=h[Ed[:,0]]
    pv=np.r_[h[Ed[:-K,1]],ht]
    sign=np.where(trial>0,1.,-1.)
    ir=np.arange(E)
    idx=np.clip((abs(trial)[:,None]>ppts).sum(axis=1)-1,0,ppts.shape[1]-2)
    x0,x1=ppts[ir,idx],ppts[ir,idx+1]
    cl[f]=np.where(sign>0,x0,-x1);cu[f]=np.where(sign>0,x1,-x0)
    for x in [x0,x1]:
        add((alpha-1)*L*x**alpha,(pu,-sign),(pv,sign),(f,sign*L*alpha*x**(alpha-1)))
    slope=L*(x1**alpha-x0**alpha)/(x1-x0)
    add(L*x0**alpha-slope*x0,(pu,sign),(pv,-sign),(f,-slope*sign))
    a1,a2=zip(*terms)
    ans=linprog(obj,sparse.vstack(a1),np.concatenate(a2),mass,-a['demand'][:,t],bounds=np.column_stack((cl,cu)),method='highs-ds',options=opts)
    if not ans.success:return None
    fq=ans.x[f];H=ans.x[h]
    pt=np.zeros(P);pt[ip]=ans.x[q]
    return H,fq,pt

def design(On,Phi):
    HS=np.zeros((J+R+K,T+1));f=np.zeros((E+V+P,T));HS[-K:,0]=ini;HS[J:J+R]=a["reservoir_heads"]
    H=np.full(J,89.);count=0
    for t in range(T):
        ht=HS[-K:,t]
        H,fq,pt=hydro(H,t,ht,On[:,t])
        res=dispatch(t,ht,On[:,t],fq,pt,Phi)
        if res is not None:H,fq,pt=res
        else:count+=1
        HS[:J,t]=H;HS[-K:,t+1]=ht+fq[-K:]/area
        f[:E,t]=fq;f[-P:,t]=pt
    HS[:J,T]=H
    return dict(head=HS,flow=f,direction=(f>0).astype('i1'),valve=np.zeros((V,T),dtype='i1'),tank_flow=-f[E-K:E])
def plan(nExtra=7,offIndices=(28,),night=32):
    on=start_on(night,16)
    for t in range(T):
        if 7<=t%24<7+nExtra:on[4,t]=True
        if not 7<=t%24<21:
            for k in offIndices:on[k,t]=False
    return on


def solve(data,arrays):
    init(data,arrays)
    phi=np.array([2.25,.8,.75,1.95,1.2,.9])
    sol=design(plan(9,(28,22)),phi)
    score=water208.verify(d,a,sol)
    if not score['passed']:
        sol=execute(start_on(32,17))
        score=water208.verify(d,a,sol)
    assert score["passed"]
    return sol

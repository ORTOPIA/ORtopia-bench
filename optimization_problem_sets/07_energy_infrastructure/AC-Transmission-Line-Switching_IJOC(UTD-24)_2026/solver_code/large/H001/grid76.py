import numpy as np
import scipy.sparse as sp


def partition(a,k):
    grid=a['f'][:24576].reshape(128,192)
    cls=np.empty(24576,int)
    i,j=np.indices(grid.shape)
    cls[grid]=(i//k)*(192//k)+j//k
    edge=np.where(cls[a['f']]==cls[a['t']],cls[a['f']],-1)
    for h in range(cls.max()+1):
        yield np.where(cls==h)[0],np.where(edge==h)[0]

class Ac:
 def __init__(s,a,ix,ed):
    s.ix=ix;s.ed=ed
    s.a=a
    s.n=n=len(ix)
    s.f=np.searchsorted(ix,a['f'][ed])
    s.t=np.searchsorted(ix,a['t'][ed])
    y=a['y'][ed];T=a['tap'][ed];s.tap=T
    s.A=np.conj(y+1j*a['charge_f'][ed])/abs(T)**2
    s.B=np.conj(y)/T
    s.C=np.conj(y+1j*a['charge_t'][ed])
    s.D=np.conj(y)/np.conj(T)
    s.rate=a['rating'][ed]
    s.load=a['demand'][ix]
    s.pc=a['pcap'][ix];s.qc=a['qcap'][ix]
    s.c=a['c1'][ix];s.k=a['c2'][ix]
    s.shunt=a['shunt_q'][ix]
    s.qload=a['qload'][ix]

 def calc(s,v,t,on):
    W=v[s.f]*v[s.t]*np.exp(1j*(t[s.f]-t[s.t]))
    r=s.A*v[s.f]**2-s.B*W
    q=s.C*v[s.t]**2-s.D*W.conj()
    net=s.load+1j*(s.qload+s.shunt*v**2)
    np.add.at(net,s.f,r*on)
    np.add.at(net,s.t,q*on)
    return W,r,q,net.real,net.imag

 def validity(s,v,t,on):
    W,r,q,p,y=s.calc(v,t,on)
    bad=max(np.max(-p),np.max(p-s.pc),np.max(abs(y)-s.qc),np.max(on*np.maximum(abs(r),abs(q))-s.rate))
    return bad,float(p@(s.c+s.k*p))

 def solve(s,v,t,on,stage=0,verbose=False):
    import clarabel
    n=s.n
    m=on.sum()
    W,r,q,real,imag=s.calc(v,t,on)
    f=s.f[on];g=s.t[on]
    # Linearized complex AC branch flows around the previous iterate
    A=s.A[on];C=s.C[on]
    BW=s.B[on]*W[on];DW=s.D[on]*W[on].conj()
    cols=np.column_stack([f,g,n+f,n+g])
    def js(c):
        return sp.csr_matrix((np.column_stack(c).ravel(),cols.ravel(),np.arange(m+1)*4),shape=(m,6*n))
    row=js((2*A*v[f]-BW/v[f],-BW/v[g],-1j*BW,1j*BW))
    end=js((-DW/v[f],2*C*v[g]-DW/v[g],1j*DW,-1j*DW))
    II=np.arange(n)
    def unit(idx,k=1):
        vals=np.broadcast_to(k,len(idx))
        return sp.csr_matrix((vals,idx,np.arange(len(idx)+1)),shape=(len(idx),6*n))
    def total(i,B):
        return sp.csr_matrix((np.ones(m),(i,np.arange(m))),shape=(n,m))@B
    J=total(f,row)+total(g,end)+unit(II,2j*s.shunt*v)
    pg=unit(II+2*n);qg=unit(II+3*n);ex=unit(II+4*n);ey=unit(II+5*n)
    eq=sp.vstack((J.real-pg,J.imag-qg))
    out=[eq];rhs=[np.r_[-real,-imag]]
    low=np.r_[s.a['vlo'][s.ix]-v+1.e-5,-1.2-t,np.zeros(2*n)]
    high=np.r_[s.a['vhi'][s.ix]-v-1.e-5,1.2-t,np.full(2*n,10)]
    vr=unit(np.r_[II,II+n,II+4*n,II+5*n])
    delta=unit(n+f)-unit(n+g)
    terms=t[f]-t[g]
    margin=(.011,.004,.0006,.00008,.00001,.00001)[min(5,stage)]
    bound=(.965,.985,.996,.999,.9997,.9999)[min(5,stage)]
    box=sp.vstack((vr,-vr,pg-ex,-pg-ex,qg-ey,-qg-ey,delta,-delta))
    out.append(box)
    rhs.append(np.r_[high,-low,s.pc-margin,-np.ones(n)*margin,s.qc-margin,s.qc-margin,s.a["angle_hi"][s.ed[on]]-terms-.0001,terms-s.a["angle_lo"][s.ed[on]]-.0001])
    cones=[clarabel.ZeroConeT(2*n),clarabel.NonnegativeConeT(box.shape[0])]
    # Linearized limits with an inscribed polygon or exact second order cone
    for h,b in ((r[on],row),(q[on],end)):
        soc=sp.vstack((sp.csr_matrix((m,6*n)),-b.real,-b.imag),format='csr')[np.arange(3*m).reshape(3,m).T.ravel()]
        out.append(soc)
        rhs.append(np.column_stack((s.rate[on]*bound,h.real,h.imag)).ravel())
        cones.extend(clarabel.SecondOrderConeT(3) for _ in range(m))
    # Positive loss Hessian approximation on voltage and angle differences
    inc=sp.coo_matrix((np.tile([1.,-1.],m),(np.repeat(np.arange(m),2),cols[:,:2].ravel())),shape=(m,n)).tocsr()
    reg=inc.T@sp.diags(3.6*s.a['y'][s.ed[on]].real)@inc
    reg+=sp.eye(n)*.03
    P=sp.block_diag((reg,reg,sp.diags(2*s.k),sp.csr_matrix((3*n,3*n))),format='csc')
    c=np.r_[np.zeros(2*n),s.c,np.zeros(n),np.full(2*n,30.)]
    opts=clarabel.DefaultSettings()
    opts.max_threads=1;opts.verbose=verbose
    opts.direct_solve_method='qdldl'
    opts.tol_gap_rel=1.e-6;opts.tol_feas=2.e-8;opts.max_iter=60
    result=clarabel.DefaultSolver(P,c,sp.vstack(out,format='csc'),np.concatenate(rhs),cones,opts).solve()
    x=np.asarray(result.x)
    return v+x[:n],t+x[n:2*n],x[4*n:].max(),result

 def initial(s):
    r=np.maximum(abs(s.A-s.B),abs(s.C-s.D))/s.rate
    return np.ones(s.n),np.zeros(s.n),r<.95


def decode(a,v,theta,on):
    f,t=a['f'],a['t']
    e=len(f)
    err=theta[f]-theta[t]
    angle=err*on
    assert np.all((angle>=a['angle_lo'])&(angle<=a['angle_hi']))
    cos=on*np.cos(angle);sin=on*np.sin(angle)
    W=v[f]*v[t]*(cos+1j*sin)
    w=v**2;wf=w[f]*on;wt=w[t]*on
    y=a['y'];T=a['tap'];t2=abs(T)**2
    sf=np.conj(y+1j*a['charge_f'])*wf/t2-np.conj(y)*W/T
    st=np.conj(y+1j*a['charge_t'])*wt-np.conj(y)*np.conj(W)/np.conj(T)
    net=a['demand']+1j*(a['qload']+a['shunt_q']*w)
    np.add.at(net,f,sf)
    np.add.at(net,t,st)
    ell=t2*abs(sf)**2/w[f]
    d1=(v-a['vlo'])/(a['vhi']-a['vlo'])
    pair=np.column_stack([(1-d1[f])*(1-d1[t]),(1-d1[f])*d1[t],d1[f]*(1-d1[t]),d1[f]*d1[t]])
    def mix(lo,hi,val):
        s=(val-lo)/(hi-lo)
        return (pair[:,:,None]*np.column_stack((1-s,s))[:,None,:]*on[:,None,None]).reshape(e,8)
    lc=mix(np.minimum(np.cos(a['angle_lo']),np.cos(a['angle_hi'])),1,np.cos(angle))
    ls=mix(np.sin(a['angle_lo']),np.sin(a['angle_hi']),np.sin(angle))
    x=np.concatenate([np.ravel(r)for r in (net.real,net.imag,v,w,theta,on,angle,cos,sin,wf,wt,W.real,W.imag,sf.real,sf.imag,st.real,st.imag,ell,lc,ls)])
    return dict(primal=x)

def score(s,v,t,on,result):
    w,r,y,p,q=s.calc(v,t,on)
    price=np.asarray(result.z)[:s.n]+1j*np.asarray(result.z)[s.n:2*s.n]
    val=(price[s.f].conj()*r+price[s.t].conj()*y).real
    return val,np.maximum(abs(r),abs(y))/s.rate


def run(a,k):
    v1=np.ones(len(a['demand']));t1=np.zeros_like(v1);on1=np.zeros_like(a['f'],bool)
    rng=np.random.default_rng(2676)
    for rr,(ix,ed) in enumerate(partition(a,k)):
        s=Ac(a,ix,ed)
        v,t,on=s.initial()
        old=(float(s.load@(s.c+s.k*s.load)),np.ones(s.n),np.zeros(s.n),np.zeros_like(on),None)
        ns=np.zeros(len(ed))
        for it,amount in enumerate((0,.06,.033,.025,.015)):
            trial=on.copy()
            if it:
                if old[-1] is None:break
                _,v,t,on,r=old
                trial=on.copy()
                val,stress=score(s,v,t,on,r)
                proposals=np.where(on,val,np.where(stress>1.04,-100.,-val))
                proposals*=rng.uniform(.8,1.2,len(val))*np.exp(-ns)
                ids=np.argsort(-proposals)
                cut=ids[:int(on.sum()*amount)]
                cut=cut[proposals[cut]>1.e-5]
                trial[cut]=~trial[cut]
                ns[cut]+=1.6
            for st in ([0,1,2,4] if not it else [1,2,4]):
                v,t,z,r=s.solve(v,t,trial,st)
                viol,c=s.validity(v,t,trial)
                if viol<=0 and c<old[0]:
                    old=c,v,t,trial,r
            if not it and old[-1] is None:
                _,r1,s1,p,q=s.calc(v,t,trial)
                trouble=(p<0)|(p>s.pc)|(abs(q)>s.qc)
                trial=trial & (~(trouble[s.f]|trouble[s.t])) & (np.maximum(abs(r1),abs(s1))<s.rate)
                for st in [1,2,4]:
                    v,t,z,r=s.solve(v,t,trial,st)
                    viol,c=s.validity(v,t,trial)
                    if viol<=0 and c<old[0]:old=c,v,t,trial,r
        best,v,t,on,r=old
        v1[ix]=v;t1[ix]=t;t1[ix]-=t1[ix[0]];on1[ed]=on
    t1-=t1[0]
    return v1,t1,on1


def solve(d,a):
    v,t,on=run(a,32)
    return decode(a,v,t,on)

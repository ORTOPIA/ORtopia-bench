from grid import *
def flip_table(x,price):
    """All isolated flips at the current opening vector. No derivative approximation within a flip."""
    one=x[first];two=~one&x[second]
    phi=np.column_stack((x,one|(two&ok2)))
    m=(phi*mu).sum(1)-a['threshold'];v=(phi*diag).sum(1);f=(phi*factor).sum(1)
    def rate(m,v,f):
        sq=np.maximum(0,m)**2
        return sq/(sq+n*v+f*f)
    q=x*rate(m,v,f)
    sign=1-2*x.astype(int)
    fi=(idx[:,None]*n+first).ravel()
    se=(idx[:,None]*n+second).ravel()
    def gather(u,v):
        return (np.bincount(fi,weights=u.ravel(),minlength=n*n)+np.bincount(se,weights=v.ravel(),minlength=n*n)).reshape(n,n)
    def move(M,base):
        dm=gather(M[:,1:]*~(ok2&x[second]),M[:,1:]*ok2*~one)
        dm[idx,idx]+=M[:,0]
        return base[:,None]+dm*sign
    q1=rate(move(mu,m),move(diag,v),move(factor,f))
    q1diag=q1.diagonal().copy()
    q1*=x[:,None]
    q1[idx,idx]=(~x)*q1diag
    def aggregate(v1,v2,bias=0):
        p=(one*v1+two*v2).sum(1)+bias
        dp=gather(v1-v2*x[second],v2*~one)
        current=q@p
        new=q1.T@p+np.einsum('ij,ij->j',dp,q1)*sign
        return current,new-current
    cost,dc=aggregate(h1*price[first],h2*price[second])
    coverage,dw=aggregate(5*wt*short,5*wt*long,B)
    direct=gather(h1,h2*~one)
    amount=q@direct
    amount[~x]=np.einsum('ij,ij->j',direct[:,~x],q1[:,~x])
    return cost,coverage/ALL,dc,dw/ALL,amount
def limited_relocate(x,p,price,data,seed=0,radius=10,seconds=5):
    rng=np.random.default_rng(16510+seed)
    c,s,dc,dw,amount=flip_table(x,price)
    assert np.allclose(amount[x],data[1][x])
    # Shortlist with rank based on the isolated change, adjusted by the value of coverage.
    sign=1-2*x.astype(int)
    grad=dc-14e6*dw
    choices=np.argsort(grad+rng.uniform(0,650,n))[:100]
    use=np.zeros(n,bool);use[choices]=True
    # Allow production switches around the released sites, and freeze other station assignments.
    active=use.copy()
    for step in [-2,-1,1,2]:active|=np.roll(use,step)
    j=idx[use|x];J=len(j)
    ok=(cheap[:,j]<=cheap[:,j].min(0)+2)&active[j][None,:]
    ok[p[j[x[j]]],np.where(x[j])[0]]=True
    si,col=np.where(ok);tgt=j[col];K=len(si)
    bias=dc*sign-amount*(price-a['site_cost'])
    est=np.rint(amount).astype(int)
    obj=np.r_[cheap[si,tgt]*est[tgt]+bias[tgt],l+r-np.roll(r,-1),l-r+np.roll(r,-1),high-r]
    prod=sp.csc_matrix((est[tgt],(si,np.arange(K))),shape=(n,K))
    power=sp.hstack([prod,balance,-balance],format='csc')
    ub=sp.vstack([sp.hstack([power,-sp.eye(n)]),sp.hstack([-power,sp.csc_matrix((n,n))])],format='csc')
    station=sp.csc_matrix((np.ones(K),(col,np.arange(K))),shape=(J,K+3*n))
    ring=sp.csc_matrix(np.r_[np.zeros(K),np.ones(n),-np.ones(n),np.zeros(n)][None,:])
    cov=sp.csc_matrix(np.r_[dw[tgt]*sign[tgt]*1e5,np.zeros(3*n)][None,:])
    trust=sp.csc_matrix(np.r_[sign[tgt],np.zeros(3*n)][None,:])
    rows=sp.vstack([ub,station,ring,cov,trust],format='csc')
    covtarget=(1.00005-s+(dw*sign)@x)*1e5
    low=np.r_[np.full(2*n,-np.inf),~use[j],0,covtarget,-np.inf]
    up=np.r_[cap,np.zeros(n),np.ones(J),0,np.inf,radius-x.sum()]
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        sol=milp(obj,integrality=np.r_[np.ones(K),np.zeros(3*n)],bounds=Bounds(np.zeros(len(obj)),np.r_[np.ones(K),np.full(3*n,np.inf)]),constraints=LinearConstraint(rows,low,up),options={'threads':1,'time_limit':seconds,'mip_rel_gap':.000005})
    if sol.x is None:return None
    pick=sol.x[:K]>.5
    sx=np.zeros(n,bool);sp0=np.zeros(n,dtype=int)
    sx[tgt[pick]]=True;sp0[tgt[pick]]=si[pick]
    print('MIP switches',np.sum(x!=sx),np.sum(p!=sp0),s+dw@(x!=sx),flush=True)
    return sx,sp0
def relocate(seconds):
    started=time.monotonic()
    x,p,the=decisions();data=loads(x)
    best=proxycost(x,p,the,data[1],data[3])
    lp,price,_=electricity(x,data[1],K=10)
    print('Start',best,'LP',lp,flush=True)
    for rnd in range(20):
        spare=seconds-(time.monotonic()-started)-4
        if spare<3:break
        val=limited_relocate(x,p,price,data,seed=rnd,radius=[6,10,14,8][rnd%4],seconds=min(6,spare))
        if val is None:continue
        sx,sp0=val
        if np.array_equal(x,sx) and np.array_equal(p,sp0):continue
        dd=loads(sx)
        if dd[0]<1:
            print('slack violated',dd[0],flush=True)
            continue
        theta=fixedgrid(sx,sp0,dd[3])
        value=proxycost(sx,sp0,theta,dd[1],dd[3])
        print('trial',rnd,value,dd[0],time.monotonic()-started,flush=True)
        if value<best:
            x,p,the,data,best=sx,sp0,theta,dd,value
            _,price,_=electricity(x,data[1],K=10)
    if best<read()['strict_candidate']-.001:offer(solobj(x,p,the),'exact_single_site_marginals_joint_grid')
    else:log('exact_single_site_marginals_joint_grid',value=best,improved=False)
if __name__=='__main__':relocate(int(sys.argv[1]))

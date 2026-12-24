from verify161 import *
cap=a['renew_cap'];l=a['line_cost'];r=a['renew_cost'];high=a['import_cost']
cheap=a['shipping']+a['plant_cost'][:,None]+a['renew_cost'][:,None]
balance=sp.eye(n,format='csc')-sp.csc_matrix((np.ones(n),((idx+1)%n,idx)),shape=(n,n))
def loads(x):
    _,coverage,load,q=evaluate(x,initial()[1])
    one=x[first];two=~one&x[second]
    floors=np.bincount(np.where(one,first,second).ravel(),weights=((one*h1+two*h2)*np.floor(q*65536)[:,None]).ravel(),minlength=n).astype(np.int64)
    return coverage,load,q,floors
def integer_angles(f,pc):
    g=np.floor(f+1e-5).astype(int)
    m=-int(g.sum())
    assert 0<=m<=n,(m,float(f.sum()))
    gen=pc+g-np.roll(g,1)
    assert gen.min()>=0
    if m:
        out=np.roll(idx,-m)
        edge=((abs(g+1)-abs(g))*l)
        prefix=np.cumsum(np.r_[0,edge,edge])
        extra=prefix[idx+m]-prefix[idx]+np.where(gen>=cap,high,r)-np.where(gen[out]>cap[out],high[out],r[out])
        extra[gen[out]<1]=1000000000
        g[(np.arange(m)+extra.argmin())%n]+=1
    assert g.sum()==0 and np.min(pc+g-np.roll(g,1))>=0
    theta=np.r_[0,-np.cumsum(g)[:-1]]
    theta-=(theta.min()+theta.max())//2
    assert abs(theta).max()<=100000
    return theta
def solobj(x,p,th):return {'decisions':dict(opened=x.astype(int).tolist(),producer=p.astype(int).tolist(),angles=th.astype(int).tolist())}
def fixedgrid(x,p,floors):
    pc=np.bincount(p,weights=floors,minlength=n).astype(np.int64)//65536
    obj=np.r_[l+r-np.roll(r,-1),l-r+np.roll(r,-1),high-r]
    eq=sp.csc_matrix(np.r_[np.ones(n),-np.ones(n),np.zeros(n)][None,:])
    ub=sp.vstack([sp.hstack([balance,-balance,-sp.eye(n)]),sp.hstack([-balance,balance,sp.csc_matrix((n,n))])])
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        sol=linprog(obj,A_ub=ub,b_ub=np.r_[cap-pc,pc],A_eq=eq,b_eq=[0],method='highs',options={'threads':1})
        assert sol.success
    theta=integer_angles(sol.x[:n]-sol.x[n:2*n],pc)
    return theta
def proxycost(x,p,theta,load,floors):
    flow=theta-np.roll(theta,-1);net=flow-np.roll(flow,1)
    pc=np.bincount(p,weights=floors,minlength=n).astype(np.int64)//65536
    avail=pc+net
    assert avail.min()>=0
    price=a['site_cost']+a['shipping'][p,idx]+a['plant_cost'][p]+high[p]
    return load@price + abs(flow)@l+net@high-np.minimum(cap,avail)@(high-r)
def solve_dispatch(x,p,data,active,sec=6,cut=3):
    coverage,load,q,floors=data
    j=idx[x];J=len(j)
    L=(floors//65536).astype(int)
    allowed=(cheap[:,j]<=cheap[:,j].min(0)+cut)&active[j][None,:]
    allowed[p[j],np.arange(J)]=True
    src,col=np.where(allowed)
    tar=j[col];K=len(src)
    costs=L[tar]*cheap[src,tar]+(load[tar]-L[tar])*(a['shipping'][src,tar]+a['plant_cost'][src]+r[src])
    obj=np.r_[costs,l+r-np.roll(r,-1),l-r+np.roll(r,-1),high-r]
    prod=sp.csc_array((L[tar],(src,np.arange(K))),shape=(n,K))
    power=sp.hstack([prod,balance,-balance],format='csc')
    ub=sp.vstack([sp.hstack([power,-sp.eye(n)]),sp.hstack([-power,sp.csc_matrix((n,n))])],format='csc')
    station=sp.csc_array((np.ones(K),(col,np.arange(K))),shape=(J,K+3*n))
    eq=sp.vstack([station,sp.csc_matrix(np.r_[np.zeros(K),np.ones(n),-np.ones(n),np.zeros(n)][None,:])],format='csc')
    d=np.r_[np.ones(J),0];b=np.r_[cap,np.zeros(n)]
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        rows=sp.vstack([eq,ub],format='csc')
        low=np.r_[d,np.full(2*n,-np.inf)];up=np.r_[d,b]
        sol=milp(obj,integrality=np.r_[np.ones(K),np.zeros(3*n)],bounds=Bounds(np.zeros(len(obj)),np.r_[np.ones(K),np.full(3*n,np.inf)]),constraints=LinearConstraint(rows,low,up),options={'threads':1,'time_limit':max(.5,sec),'mip_rel_gap':.00001})
    if sol.x is None:return p.copy()
    chosen=sol.x[:K]>.5
    new=p.copy();new[tar[chosen]]=src[chosen]
    assert chosen.sum()==J and len(np.unique(tar[chosen]))==J
    return new
def dispatch_round(seconds):
    start=time.monotonic();end=start+seconds
    x,p,t0=decisions()
    data=loads(x);s,load,q,floors=data
    best=proxycost(x,p,t0,load,floors)
    th=fixedgrid(x,p,floors)
    adj=proxycost(x,p,th,load,floors)
    if adj<best:best=adj;t0=th
    print('start',s,best,flush=True)
    for loop in range(14):
        wall=end-time.monotonic()-3
        if wall<1:break
        # Frozen exterior, overlapping local windows; dispatch is free over the full ring.
        width=165 if loop<7 else 210
        active=(np.mod(p-(147*loop+33),n)<width)
        qsrc=solve_dispatch(x,p,data,active,sec=min(6,wall),cut=3)
        qth=fixedgrid(x,qsrc,floors)
        value=proxycost(x,qsrc,qth,load,floors)
        print(loop,'time',round(time.monotonic()-start,2),'active',sum(x&active),'changed',sum(qsrc!=p),'cost',value,flush=True)
        if value<best:best=value;p=qsrc;t0=qth
    if best<read()['strict_candidate']-.001:
        offer(solobj(x,p,t0),'frozen_sites_grid_redesign')
    else:log('frozen_sites_grid_redesign',value=best,improved=False)
    print('elapsed',time.monotonic()-start,'best',best,flush=True)
if __name__=='__main__':dispatch_round(int(sys.argv[1]))

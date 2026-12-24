"""Sparse exact OD updates and cost-guided two plus two exchanges."""
from exchange import *
class Increment:
    def __init__(self,x):
        self.x=x.copy()
        self.one=one=x[first]
        self.two=two=~one & x[second]
        self.good=good=one|(two&ok2)
        phi=np.column_stack((x,good))
        self.mom=[(m*phi).sum(1) for m in (mu,diag,factor)]
        self.mom[0]-=a['threshold']
        self.weight=B+5*(wt*(short*one+long*two)).sum(1)
        self.L=np.bincount((idx[:,None]*n+np.where(one,first,second)).ravel(),weights=(one*h1+two*h2).ravel(),minlength=n*n).reshape(n,n)
        def by_column(matrix):
            return np.split(np.argsort(matrix.ravel(),kind='stable'),np.cumsum(np.bincount(matrix.ravel(),minlength=n))[:-1])
        self.fo=by_column(first);self.se=by_column(second)
    def trial(self,sites):
        x=self.x.copy(); x[sites]=~x[sites]
        events=np.unique(np.concatenate([row[j] for row in (self.fo,self.se) for j in sites]))
        i,u=np.divmod(events,n-1)
        a1=first[i,u];a2=second[i,u]
        o=x[a1];t=(~o)&x[a2]
        dp=(o|(t&ok2[i,u])).astype(np.int64)-self.good[i,u]
        di=o.astype(np.int64)-self.one[i,u];dj=t.astype(np.int64)-self.two[i,u]
        def inc(w,M):
            s=w+np.bincount(i,weights=dp*M[i,1+u],minlength=n)
            s[sites]+=(2*x[sites].astype(np.int64)-1)*M[sites,0]
            return s
        m,v,f=[inc(w,M) for w,M in zip(self.mom,(mu,diag,factor))]
        sq=np.maximum(0,m)**2
        q=x*sq/(sq+n*v+f*f)
        w=self.weight+np.bincount(i,weights=5*wt[i,u]*(short[i,u]*di+long[i,u]*dj),minlength=n)
        ratio=q@w/ALL
        return x,ratio,q,(a1,a2,i,di*h1[i,u],dj*h2[i,u])
    def load(self,rate,delta):
        a1,a2,i,change1,change2=delta
        return rate@self.L+np.bincount(a1,weights=change1*rate[i],minlength=n)+np.bincount(a2,weights=change2*rate[i],minlength=n)
    def check(self):
        rng=np.random.default_rng(808)
        for nr in [1,2,4,7]:
            s=rng.choice(n,nr,replace=False)
            x,cov,q,dd=self.trial(s)
            full=loads(x)
            assert abs(full[0]-cov)<1e-12 and np.max(abs(full[2]-q))<1e-13
            assert np.max(abs(full[1]-self.load(q,dd)))<1e-8
            assert np.array_equal(full[3],self.load(np.floor(65536*q),dd))
        print('OD updates agree for 1,2,4,7 toggles',flush=True)
def propose(x,change,dw,cov,lam,kpairs=1500):
    i=idx[x];j=idx[~x]
    slack=dw[i,None]+dw[j]
    dcost=change[i,None]+change[j]
    cost=dcost-lam*slack
    best=np.argpartition(cost.ravel(),kpairs)[:kpairs]
    ii,jj=np.unravel_index(best,cost.shape)
    D=slack[ii,jj];C=dcost[ii,jj]
    rem=i[ii];new=j[jj]
    order=np.argsort(D)
    pos=np.searchsorted(D[order],1.00002-cov-D)
    p=np.repeat(np.arange(len(D)),36)
    q=order[np.clip(pos[:,None]+np.arange(-18,18)[None,:],0,len(D)-1).ravel()]
    ok=(p!=q)&(rem[p]!=rem[q])&(new[p]!=new[q])
    p=p[ok];q=q[ok];u=D[p]+D[q]+cov-1;w=C[p]+C[q]
    # Include isolated swaps. Use stochastic tolerance bands in the approximate slack so
    # that higher-order coverage terms can rescue apparently infeasible joint moves.
    def score(total,gap):
        return total+2.4e7*np.maximum(0,.00001-gap)+2e6*np.maximum(0,gap-.00012)
    names=np.column_stack((rem[p],rem[q],new[p],new[q]))
    singles=np.column_stack((i[ii],j[jj],-np.ones((len(ii),2),int)))
    names=np.vstack([names,singles])
    vals=np.r_[score(w,u),score(C,D+cov-1)]
    for l1 in np.argsort(vals):
        yield tuple(sorted(t for t in names[l1] if t>=0))
def multiswap(seconds,startseed=0,checks=True):
    tic=time.monotonic();end=tic+seconds
    x,p,theta=decisions()
    data=loads(x)
    best=proxycost(x,p,theta,data[1],data[3])
    rng=np.random.default_rng(1671+startseed)
    for cycle in range(6):
        if time.monotonic()>end-9:break
        engine=Increment(x)
        if checks and cycle==0:engine.check()
        lp,price,dual=electricity(x,data[1],K=10)
        c,cov,dc,dw,amount=flip_table(x,price)
        plus,minus=finite_grid(x,p,theta,data)
        seen=set();runs=0;tested=0
        old=best
        # Each stage compares prices at the same allocation.
        move=None
        for stage,weight in enumerate((.55,.94,.24,.77,.46,.9)):
            if time.monotonic()>end-6:break
            rp=weight*plus+(1-weight)*dual
            rm=weight*minus+(1-weight)*dual
            ell=a['shipping']+(a['plant_cost']+rp)[:,None]
            near=ell.argmin(0);est=a['site_cost']+ell.min(0)
            marginal=a['site_cost']+a['shipping'][p,idx]+a['plant_cost'][p]+rm[p]
            diff=np.where(x,marginal-price,est-price)
            change=dc+np.where(x,-amount*diff,amount*diff)
            if stage>=2:change+=rng.normal(0,100+65*stage,n)
            lam=(13.9e6,13.1e6,14.2e6,14.0e6,13.7e6,14e6)[stage]
            ranked=[]
            total=0
            for sites in propose(x,change,dw,cov,lam):
                if total>=520 or time.monotonic()>end-7:break
                s=list(sites)
                key=(sites,tuple(near[j] for j in sites if not x[j]))
                if key in seen:continue
                seen.add(key)
                total+=1;runs+=1
                xx,cc,q,delta=engine.trial(s)
                if cc<1:continue
                load=engine.load(q,delta)
                score=(load-data[1])@price+sum(diff[j]*(load[j]-data[1][j]) for j in sites)
                ranked.append((score,sites))
            for estimate,sites in sorted(ranked)[:48]:
                if time.monotonic()>end-5:break
                s=list(sites)
                xx,cc,q,delta=engine.trial(s)
                pp=p.copy();pp[s]=np.where(xx[s],near[s],0)
                load=engine.load(q,delta)
                floors=engine.load(np.floor(q*65536),delta).astype(np.int64)
                tt=fixedgrid(xx,pp,floors)
                value=proxycost(xx,pp,tt,load,floors);tested+=1
                if value<best-.001:
                    print('gain',cycle,stage,round(time.monotonic()-tic,1),sites,round(value,6),cc,flush=True)
                    best=value;move=(xx,pp,tt,sites)
            print('stage',cycle,stage,runs,tested,'best',round(best,5),round(time.monotonic()-tic,2),flush=True)
            if best<old-700 or (best<old-100 and stage>=1):break
        if move is None:break
        x,p,theta,sites=move
        data=loads(x)
        assert abs(best-proxycost(x,p,theta,data[1],data[3]))<.001 and data[0]>=1
        offer(solobj(x,p,theta),'sparse_multi_site_exchange')
        if time.monotonic()>end-10:break
        # Free suppliers in local neighborhoods of changed plants, with integer flow repair.
        active=np.zeros(n,bool)
        for site in sites:
            active|=np.minimum((p-site)%n,(site-p)%n)<=8
            active|=np.minimum((idx-site)%n,(site-idx)%n)<=6
        pp=solve_dispatch(x,p,data,active,sec=3,cut=3)
        tt=fixedgrid(x,pp,data[3])
        value=proxycost(x,pp,tt,data[1],data[3])
        if value<best-.001:
            p,theta,best=pp,tt,value
            offer(solobj(x,p,theta),'sparse_multi_site_supply_reoptimization')
    log('sparse_exchange_search',value=best,elapsed=round(time.monotonic()-tic,3),seed=startseed)
if __name__=='__main__':multiswap(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 0)

from reroute import *
def finite_grid(x,p,theta,data):
    f=theta-np.roll(theta,-1)
    pc=np.bincount(p,weights=data[3],minlength=n).astype(np.int64)//65536
    gen=pc+f-np.roll(f,1)
    radius=5
    offsets=np.arange(-radius,radius+1)
    gidx=(idx[:,None]+offsets)%n
    eidx=gidx[:,:-1]
    paths=np.zeros((len(offsets),len(offsets)-1))
    for k,j in enumerate(offsets):
        if j<0:paths[k,k:radius]=1
        if j>0:paths[k,radius:k]=-1
    estimates=[]
    for sign in (1,-1):
        supply=gen[gidx].copy().astype(float)
        flow=f[eidx].copy().astype(float)
        total=np.zeros(n)
        for k in range(15):
            # Independent residual delivery trials. DC closure is restored by fixedgrid on every exact candidate.
            amount=sign*100
            extra=amount*high[gidx]-(np.minimum(cap[gidx],supply+amount)-np.minimum(cap[gidx],supply))*(high[gidx]-r[gidx])
            cost=extra+((abs(flow[:,None,:]+amount*paths)-abs(flow[:,None,:]))*l[eidx][:,None,:]).sum(2)
            cost[supply+amount<0]=1e5
            target=cost.argmin(1)
            total+=cost[idx,target]
            supply[idx,target]+=amount
            flow+=paths[target]*amount
        estimates.append(np.clip(total/(1500*sign),1.5,12))
    return estimates
def swaps(seconds,limit=120):
    started=time.monotonic()
    x,p,th=decisions();data=loads(x)
    best=proxycost(x,p,th,data[1],data[3])
    val,price,dual=electricity(x,data[1],K=10)
    cur,cov,dc,dw,amount=flip_table(x,price)
    add,remove=finite_grid(x,p,th,data)
    x0=x.copy();p0=p.copy()
    for weight in [.55,.95,.2]:
        rp=weight*add+(1-weight)*dual
        rm=weight*remove+(1-weight)*dual
        ell=a['shipping']+(a['plant_cost']+rp)[:,None]
        nears=ell.argmin(0);est=a['site_cost']+ell.min(0)
        marginal=a['site_cost']+a['shipping'][p0,idx]+a['plant_cost'][p0]+rm[p0]
        change=dc+np.where(x0,-amount*(marginal-price),amount*(est-price))
        i=idx[x0];j=idx[~x0]
        slack=cov-1+dw[i,None]+dw[j][None,:]
        values=change[i,None]+change[j][None,:]
        score=values+1e8*np.maximum(0,.000005-slack)+1e7*np.maximum(0,slack-.0002)
        order=np.argsort(score.ravel())
        evaluated=0
        seen=set()
        for pos in order:
            a1,a2=np.unravel_index(pos,score.shape)
            k,other=i[a1],j[a2]
            if (k,other) in seen:continue
            seen.add((k,other))
            if time.monotonic()>started+seconds-4 or evaluated>limit:break
            xx=x0.copy();xx[[k,other]]=~xx[[k,other]]
            pp=p0.copy();pp[k]=0;pp[other]=nears[other]
            dd=loads(xx)
            evaluated+=1
            if dd[0]<1:continue
            tt=fixedgrid(xx,pp,dd[3]);value=proxycost(xx,pp,tt,dd[1],dd[3])
            if value<best:
                print('better',round(time.monotonic()-started,2),k,other,value,dd[0],flush=True)
                x,p,th,best=xx,pp,tt,value
        print('stage',weight,evaluated,best,flush=True)
        if time.monotonic()>started+seconds-4:break
    if best<read()['strict_candidate']-.001:offer(solobj(x,p,th),'finite_grid_exchange')
    else:log('finite_grid_exchange',value=best,improved=False)
if __name__=='__main__':swaps(int(sys.argv[1]))

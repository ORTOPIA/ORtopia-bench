"""P0481. Dual decomposition with flexible electricity recovery and feeder
voltage cuts. All lower-bound calculations cover continuous responses."""
import numpy as np,math,sys,time
from pathlib import Path
from fractions import Fraction as F
from scipy.optimize import linprog

def network_cut(d,a):
    # Sum all physical voltage drops to the tail and substitute real flow
    # balances. In ticks, the left side is sum(2*R*p) + sum(2*x*Q+G*I/Z)
    # with R_i=sum_{j<=i}r_j and G_i=r_i^2+x_i^2+2*r_i*R_i.
    # I>=Q^2/256 by the SOC and V<=1. Completing the square handles
    # even unbounded and scenario-specific reactive control.
    r=a['r'].astype('i8');x=a['x'].astype('i8')
    R=r.cumsum();G=r*r+x*x+2*r*R
    h=sum(F(int(u)**2*256*8192,int(g)) for u,g in zip(x,G))
    return 2*R,int((256-d['voltage_min_ticks'])*8192+math.ceil(h))

def opportunities(d,a,opps):
    # Label each unit of replenishment by a preceding trip it covers.
    # Cumulative no-overcharge and full terminal debt guarantee this
    # transportation decomposition. Ignoring any remaining battery rows
    # is a relaxation.
    arcs=[];stations=[];limits=[];items=[];offsets=[]
    for row in opps:
        origin=len(items)
        for trip,site,slots in row:
            items.append(int(a['spent'][trip]))
            for t in slots:
                arcs.extend((i,len(stations)) for i in range(origin,len(items)))
                stations.append((site,t))
    return np.array(items),np.array(arcs),np.array(stations)

def oracle(a,effective):
    # Any optimal follower can set NS=0 by setting LS=LC. Strict positive
    # NS penalties force daily equality. Optimality against zero actions
    # then implies LC payments >= compensation*LC. Pair the highest net
    # curtailment gains with the cheapest replacement energy, stopping as
    # soon as the gain vanishes. Marginal copies are integral solely by
    # the transport LP, with no restriction of the model to integer power.
    base=a['base'].astype('i8')
    T=base.shape[1]
    w=effective.shape[0]
    moves=np.zeros(effective.shape,'i8')
    payments=np.zeros((w,len(base)),'i8')
    for i in range(len(base)):
        cap=base[i]//2
        count=base[i].sum()//4
        values=effective[:,i]-a['compensation'][i]*1.
        order=np.argsort(-values,axis=1)
        qorder=np.argsort(effective[:,i],axis=1)
        def mass(k,j):
            c=cap[k]
            out=np.minimum(c,np.maximum(0,j[:,None]-c.cumsum(axis=1)+c))
            v=np.empty_like(out);np.put_along_axis(v,k,out,axis=1);return v
        lo=np.zeros(w,'i8');hi=np.full(w,count+1,'i8')
        cu=cap[order].cumsum(axis=1);qcu=cap[qorder].cumsum(axis=1)
        for _ in range(int(count).bit_length()):
            test=(lo+hi)//2
            row=np.arange(w)
            j=order[row,(cu<test[:,None]).sum(axis=1)]
            k=qorder[row,(qcu<test[:,None]).sum(axis=1)]
            yes=values[row,j]>effective[row,i,k]
            lo=np.where(yes,test,lo);hi=np.where(yes,hi,test)
        cut=mass(order,lo)
        moves[:,i]=mass(qorder,lo)-cut
        payments[:,i]=(cut*a['compensation'][i]).sum(axis=1)
    return moves,payments

def optimize(d,a,opps):
    from scipy.sparse import coo_matrix,csr_matrix,vstack
    w=d['scenarios'];B=d['nodes'];T=d['periods'];base=a['base'].astype('i8')
    price=a['price'].astype('i8')
    r,H=network_cut(d,a)
    items,arcs,st=opportunities(d,a,opps)
    # alpha_t prices a voltage row in units of price per depot tick;
    # beta_k prices charger k, gamma_bt the shared site. pi_i is the
    # minimum relaxed effective charging cost of a unit due to trip i.
    site,inv=np.unique(st[:,0]*T+st[:,1],return_inverse=True);inv=inv.ravel()
    A=np.arange(T)
    beta=T+np.arange(len(st));gamma=T+len(st)+np.arange(len(site))
    pi=gamma[-1]+1+np.arange(len(items));phi=pi[-1]+1+np.arange(B)
    n=phi[-1]+1
    i,k=arcs.T
    bus,t=st[k].T
    cols=np.column_stack((pi[i],beta[k],gamma[inv[k]],A[t]))
    m=len(cols);ones=np.ones(m)
    coefs=np.column_stack((ones,-ones,-ones,-r[bus]/r[-1]))
    mat=csr_matrix((coefs.ravel(),cols.ravel(),np.arange(m+1)*4),shape=(m,n))
    rhs=price.mean(axis=0)[t]
    objective=np.zeros(n)
    objective[A]=((base-a['pv'].mean(axis=0))*r[:,None]).sum(axis=0)/r[-1]-H/r[-1]
    objective[beta]=-d['per_charger_capacity']
    objective[gamma]=-a['site_cap'][site//T]
    objective[pi]=items;objective[phi]=1
    alpha=np.zeros(T)
    anchor=np.sum(price[:,None,:]*(base-a['pv']))/w
    best=-1e6
    for it in range(50):
        eff=price[:,None,:]+alpha[None,None,:]*r[None,:,None]/r[-1]
        moves,pay=oracle(a,eff)
        g=moves.mean(axis=0)*r[:,None]/r[-1]
        offset=(moves*price[:,None,:]).sum(axis=(0,2))/w+pay.mean(axis=0)
        new=np.zeros((B,n));new[:,A]=-g;new[np.arange(B),phi]=1
        mat=vstack((mat,csr_matrix(new)),format='csr')
        rhs=np.r_[rhs,offset]
        result=linprog(-objective,A_ub=mat,b_ub=rhs,bounds=[(0,100)]*int(phi[0])+[(None,None)]*B,method='highs')
        assert result.success
        u=result.x
        if it:
            score=(anchor+objective@v-v[phi].sum()+offset.sum()+g.sum(axis=0)@alpha)/256
            if score>best:
                best=score;save=(v[A].copy(),v[beta].copy(),v[gamma].copy())
            if it%4==0:print(it,best,(anchor-result.fun)/256,alpha.round(1),flush=True)
            if (anchor-result.fun)/256<best+1e-4:break
        v=u;alpha=u[A]
    return best,save

def initial_tau(eff,cap,comp):
    tau=np.zeros((len(eff),len(comp)))
    for i in range(len(comp)):
        u=np.repeat(eff[:,i],cap[i],axis=1)
        net=np.repeat(eff[:,i]-comp[i],cap[i],axis=1)
        r=np.sort(net,axis=1)[:,::-1]
        s=np.sort(u,axis=1)
        j=np.sum(r>s,axis=1)
        row=np.arange(len(j))
        last=np.maximum(0,j-1)
        tau[:,i]=.5*(np.maximum(r[row,j],s[row,last])+np.minimum(s[row,j],np.where(j>0,r[row,last],1.e10)))
    return tau
def merged(eff,cap,comp,supplier,tau,shared=True):
    dr=eff-tau[:,:,None]
    v=np.minimum(dr,0)*cap
    shift=(dr<0)*cap
    cut=np.zeros_like(shift)
    for g in np.unique(supplier):
        ii=np.where(supplier==g)[0]
        order=np.argsort(comp[ii],axis=0)
        opt=np.zeros((len(eff),24),dtype=eff.dtype);idx=-np.ones_like(opt,int)
        for j,h in enumerate(np.sort(comp[ii],axis=0)):
            cost=np.minimum(h-dr[:,ii],0)*cap[ii]*(comp[ii]<=h)
            val=cost.sum(axis=1)
            update=val<opt
            opt=np.minimum(opt,val)
            idx=np.where(update,h,idx)
        cut[:,ii]=(dr[:,ii]>idx[:,None,:])*cap[ii]*(comp[ii]<=idx[:,None,:])
        v[:,ii[0]]+=opt
    return v.sum((1,2)),cut-shift

def improve(d,a,alpha,iterations=40):
    base=a['base'].astype('i8')
    price=a['price'].astype('i8')
    supplier=a['supplier'];comp=a['compensation'].astype('i8')
    cap=base//2
    r,H=network_cut(d,a)
    eff=price[:,None,:]+alpha[None,None,:]*r[None,:,None]/r[-1]
    tau=initial_tau(eff,cap,comp)
    lam=np.broadcast_to(alpha,price.shape).copy()
    best=-1e50;saved=None
    for it in range(iterations):
        eff=price[:,None,:]+lam[:,None,:]*r[None,:,None]/r[-1]
        payoff,change=merged(eff,cap,comp,supplier,tau)
        total=payoff.mean()/256
        if total>best:
            best=total;saved=(lam.copy(),tau.copy())
        if it%10==0:print('joint pricing',it,total,best,flush=True)
        rate=.02/(1+it/12)
        tau+=rate*change.sum(axis=2)
        for k in np.where(alpha>0)[0]:
            assert not np.any(a['pv'][:,:,k])
            x=lam[:,k]-rate*(change[:,:,k]*r[None,:]).sum(axis=1)/r[-1]
            q=np.sort(x)[::-1];rho=(np.cumsum(q)-len(x)*alpha[k])/np.arange(1,len(x)+1)
            threshold=rho[np.where(q>rho)[0][-1]]
            lam[:,k]=np.maximum(0,x-threshold)
    return best,saved

def stated(d,a,opps,lam,tau,beta,gamma):
    # Integer scaled supports. No numerical LP objective is used.
    r,H=network_cut(d,a)
    K=100000;L=K*int(r[-1]);W=d['scenarios']
    price=a['price'].astype('i8')
    base=a['base'].astype('i8')
    comp=a['compensation'].astype('i8')
    cap=base//2
    idx,m,st=opportunities(d,a,opps)
    site,inv=np.unique(st[:,0]*d['periods']+st[:,1],return_inverse=True)
    inv=inv.ravel()
    assert np.max(lam)<80 and np.min(lam)>=0 and 0<=np.min(tau)<=np.max(tau)<80
    alpha=np.rint(lam*K).astype('i8')
    ta=np.rint(tau*L).astype('i8')
    beta=np.maximum(0,np.rint(beta*L)).astype('i8')
    gamma=np.maximum(0,np.rint(gamma*L)).astype('i8')
    effective=price[:,None,:]*L+alpha[:,None,:]*r[None,:,None]
    assert np.max(effective)<2*10**10 and W<=1536
    total=int(((base-a['pv'])*effective).sum())-int(alpha.sum())*H
    stations=effective.sum(axis=0)[st[:,0],st[:,1]]+W*(beta+gamma[inv])
    value=np.full(len(idx),2**60,dtype='i8')
    np.minimum.at(value,m[:,0],stations[m[:,1]])
    assert np.max(value)<10**15
    bill=int(value@idx)-W*(int(beta.sum())*d['per_charger_capacity']+int(gamma@a['site_cap'][site//d['periods']].astype('i8')))
    total+=bill
    # For a positive LC, the shared offer must cover compensation. Otherwise
    # decreasing LC together with the same amount of shifted load strictly
    # improves the follower. Relax all further responses and dualize equality
    # of aggregate shifts and cuts. For each hour's supplier and scenario,
    # the cheapest offer for any chosen nonempty support is the largest
    # compensation on its support, so only those levels need be considered.
    cost,_=merged(effective,cap,comp*L,a['supplier'],ta)
    assert cost.dtype.kind=='i'
    total+=int(cost.sum())
    return F(total,W*256*L)

def economic_policy(d,a,opps,slack=5200,seconds=20,allow_partial=False):
    # Mixed-integer proposal only: common offers activate entire slots
    # (strictly above compensation), and each response has at most one
    # fractional final shift slot in the order encoded by shift_bias.
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import coo_matrix
    B=d['nodes'];T=d['periods'];base=a['base'].astype('i8');p=a['price'].mean(axis=0)
    cap=base//2;day=base.sum(axis=1)//4
    cost=[];ub=[];integ=[];cons=[];lower=[];upper=[]
    def var(c,h=1,i=True):
        ix=len(cost);cost.append(c);ub.append(h);integ.append(int(i));return ix
    def row(v,l=-np.inf,h=np.inf):
        cons.append(v);lower.append(l);upper.append(h)
    inject=[[[]for _ in range(T)]for _ in range(B)]
    stations=[[[]for _ in range(T)]for _ in range(B)]
    plan=[]
    for windows in opps:
        prev=[];end=0;alloc=[]
        for trip,b,slots in windows:
            end+=int(a['spent'][trip])
            new=[]
            for t in slots:
                x=var(p[t],d['per_charger_capacity'])
                inject[b][t].append((x,1))
                stations[b][t].append((x,1))
                prev.append((x,1));new.append((t,x))
            row(prev.copy(),h=end)
            alloc.append(new)
        row(prev.copy(),end,end);plan.append(alloc)
    for b in range(B):
        for t in range(T):
            if stations[b][t]:row(stations[b][t],h=a['site_cap'][b])
    offers=[];cut=[[]for _ in range(B)]
    for g in range(d['aggregators']):
        ii=np.where(a['supplier']==g)[0]
        for t in range(T):
            opts=[]
            for price in sorted(set(int(a['compensation'][b,t])+1 for b in ii)):
                active=[b for b in ii if a['compensation'][b,t]<price]
                if p[t]<=price+8:continue
                x=var(sum((price-p[t])*cap[b,t] for b in active))
                offers.append((g,t,price,x));opts.append((x,1))
                for b in active:
                    cut[b].append((x,cap[b,t]));inject[b][t].append((x,-cap[b,t]))
            if opts:row(opts,h=1)
    shifted=[]
    for b in range(B):
        shift=[];part=[]
        row(cut[b],h=day[b])
        for t in range(T):
            full=var(p[t]*cap[b,t])
            shift.append((full,-cap[b,t]));inject[b][t].append((full,cap[b,t]))
            if allow_partial:
                frac=var(0);x=var(p[t],int(cap[b,t])-1)
                row([(x,1),(frac,-cap[b,t])],h=0)
                row([(full,1),(frac,1)],h=1)
                part.append((frac,1))
                shift.append((x,-1));inject[b][t].append((x,1))
                shifted.append((b,t,full,x))
            else:shifted.append((b,t,full,None))
        if part:row(part,h=1)
        row(shift+cut[b],0,0)
    R=np.cumsum(a['r'].astype('i8'))
    coeff=2*R[np.minimum.outer(np.arange(B),np.arange(B))]
    raw=np.einsum('ab,wbt->wat',coeff,base-a['pv'])
    # Sufficient no-loss overvoltage screen with zero capacitors during day.
    # Safety margin on final drop; accept only after full original replay.
    capacitor=a['reactive'].astype('i8').copy()
    for t in range(T):
        sunny=np.max(a['pv'][:,:,t])>0 and t not in (8,16)
        if sunny:capacitor[:,t]=0
        else:capacitor[:,t]+=np.array([0,0,135,12,0,0,0,0,0,71])
        for k in range(B):
            q=a['reactive'][:,t]-capacitor[:,t]
            qr=np.flip(np.cumsum(np.flip(q)))
            drop=int(2*(a['x'][:k+1]*qr[:k+1]).sum())
            lo=-raw[:,k,t].min()-drop if sunny else -np.inf
            hi=(256-d['voltage_min_ticks'])*8192-raw[:,k,t].max()-(slack if sunny else slack-5000)
            co=[(x,v*coeff[k,b]) for b in range(B) for x,v in inject[b][t]]
            row(co,l=lo,h=hi)
    I=[];J=[];data=[]
    for i,con in enumerate(cons):
        for j,c in con:I.append(i);J.append(j);data.append(c)
    A=coo_matrix((np.array(data,float),(I,J)),shape=(len(cons),len(cost))).tocsc()
    sol=milp(cost,integrality=integ,bounds=Bounds(np.zeros(len(cost)),ub),constraints=LinearConstraint(A,lower,upper),
             options=dict(mip_rel_gap=.0008,time_limit=seconds,threads=1))
    if sol.x is None:
        print('no plan',sol.message,flush=True)
        return None
    x=np.rint(sol.x).astype('i8')
    charging=[[[[int(t),int(x[j])]for t,j in cell if x[j]]for cell in row0]for row0 in plan]
    offer=np.zeros((d['aggregators'],T),'i8');bias=np.full((B,T),220,'i8')
    for g,t,price,j in offers:
        if x[j]:offer[g,t]=price
    for b,t,full,partial in shifted:
        if x[full]:bias[b,t]=-200
        elif partial is not None and x[partial]:bias[b,t]=-100
    return dict(charging=charging,price_weight=0,shift_fraction=16,pv_percent=100,solar_export_allowance=-1,
               offer_bias=offer.tolist(),shift_bias=bias.tolist(),capacitor=capacitor.tolist())

def solve(name,src,dest,seconds):
    import json,hashlib,os
    here=Path(__file__).resolve().parent
    root=Path(os.environ.get('OR_ROOT',str(here.parent)))
    sys.path.insert(0,str(root/'hard'))
    import feeder481 as mod
    src=Path(src);dest=Path(dest)
    raw=src.read_bytes()
    d=json.loads(raw)
    ids=[hashlib.sha256(raw).hexdigest(),hashlib.sha256(src.with_name('data.npz').read_bytes()).hexdigest()]
    assert name=='P0481-large'
    assert ids==['8e2773c7be5011b5617161f03aafdad5909804e75843b77649a1f318eb019ea1','7c562ccd8aab2d571d52bfba4dc5869f03179a053f19ab5490233469121fd85c']
    assert d['voltage_max_ticks']==256 and d['source_voltage']==1
    with np.load(src.with_name('data.npz'),allow_pickle=False) as z:a=dict(z)
    schedule,opps=mod.schedule(d,a)
    cert=here/'feeder77.npz'
    if cert.exists():
        with np.load(cert,allow_pickle=False) as z:
            dual={k:z[k] for k in ('lam','tau','beta','gamma')}
            policy=json.loads(z['policy'].tobytes())
    else:
        _,(alpha,beta,gamma)=optimize(d,a,opps)
        _,(lam,tau)=improve(d,a,alpha,145)
        dual=dict(lam=lam,tau=tau,beta=beta,gamma=gamma)
        policy=economic_policy(d,a,opps,5500,25,False)
    assert all(np.all(np.isfinite(v)) and abs(v).max()<100 for v in dual.values())
    lower=stated(d,a,opps,**dual)
    ev=mod.evaluate(d,a,opps,policy)
    if ev is None:
        policy=mod.policy_params(d,a,np.random.default_rng(4),base=True)
        policy['charging']=mod.charge(d,a,opps,np.random.default_rng(4),flat=True)
        ev=mod.evaluate(d,a,opps,policy)
    assert ev is not None
    upper,proof,ncut,moved=ev
    assert lower<=upper
    target=dest.with_name('feeder-policy.json')
    target.write_text(json.dumps(policy,allow_nan=False))
    assert mod.evaluate(d,a,opps,json.loads(target.read_bytes()))==ev
    np.savez_compressed(dest.with_name('feeder-dual.npz'),**dual)
    result=dict(case_key=name,inputs=ids,instance_sha256=ids[0],lower_bound=str(lower),
                upper_bound=str(upper),sense='min',replay=True,
                method='Aggregate-offer threshold supports, recovery-energy pricing, physical branch voltage cuts and charging windows',
                min_fleet=schedule['min_fleet'],network=proof,cut_cells=ncut,moved_cells=moved)
    dest.write_text(json.dumps(result,allow_nan=False))
    print(float(lower),float(upper),proof,flush=True)

if __name__=='__main__':
    solve(*sys.argv[1:])

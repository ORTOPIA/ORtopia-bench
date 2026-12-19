"""Explicit, sparse population-policy improvement LP for IV-04. Each column has a class and a pool endpoint."""
from itertools import product
from pathlib import Path
import numpy as np
from scipy.special import pdtr
from scipy.sparse import csr_matrix


def target_for(instance):
    return {"small":100,"medium":10_000,"large":1_000_000}[instance["case_id"].split("_")[0]]


def network(instance):
    p = instance["parameters"]
    cls = np.asarray(p["activity_class"], dtype=np.int32)-1
    pool = np.asarray(p["activity_pool"], dtype=np.int32)-1
    if len(set(zip(cls.tolist(),pool.tolist()))) != len(cls):
        raise ValueError("Expected the registered network with one activity per class-pool pair")
    return cls, pool


def design_quantiles(instance):
    """Use time/atom-mixture population quantiles to place positive floors; the simulator still uses its original clocks."""
    p = instance["parameters"]
    m = p["m"]
    T = float(p["T"])
    gamma = np.asarray(p["gamma"])
    atoms = p["arrival_law"]["atoms"]
    moments, weights = [], []
    # Short empty-system startup is handled by the policy fallback. The remaining physical horizon
    # supplies the load levels. Use infinite-server patience rates as a data-based design proxy.
    sample_times = np.linspace(T/10,T,25)
    for atom in atoms:
        ts = np.asarray(atom["knots"],float)
        lambdas = np.asarray(atom["rates"],float)
        grid = np.unique(np.r_[0,ts,sample_times])
        levels = np.stack([np.interp(grid,ts,lambdas[:,i]) for i in range(m)],axis=1)
        z = np.zeros(m)
        for j,dt in enumerate(np.diff(grid)):
            decay=np.exp(-gamma*dt)
            change=(levels[j+1]-levels[j])/dt
            z=decay*z+levels[j]*(-np.expm1(-gamma*dt))/gamma+change*(dt/gamma-(1-decay)/(gamma*gamma))
            if grid[j+1] in sample_times:
                moments.append(z.copy())
                weights.append(float(atom["weight"]))
    means = np.maximum(np.asarray(moments),0)
    weights = np.asarray(weights); weights = weights/weights.sum()
    result = []
    for i in range(m):
        max_load=float(means[:,i].max())
        counts=np.arange(max(32,int(np.ceil(max_load+12*np.sqrt(1+max_load)+16))))
        result.append(pdtr(counts[:,None],means[None,:,i]) @ weights)
    return result


def make_floors(cdf,radix):
    cuts=[1]
    for j in range(1,radix):
        # Counts 0 and the early empty transient use the incumbent policy.
        proposed = int(np.searchsorted(cdf,j/radix,side="left"))
        cuts.append(max(cuts[-1]+1,proposed))
    return np.array(cuts,dtype=np.int32)


def active_counts(cuts,staff,m,r,cls,pool):
    """A row has a strict witness iff its own bound is below the total opposite-end capacity."""
    total=int(np.prod([len(v) for v in cuts]))
    class_rows=0;pool_rows=0
    for i in range(m):
        neighbors=pool[cls==i]
        cap=staff[neighbors].sum()
        class_rows += total//len(cuts[i])*int(np.count_nonzero(cuts[i]+1e-8<cap))
    for k in range(r):
        neighbors=cls[pool==k]
        boxes=[cuts[i] for i in neighbors]
        combinations=int(np.prod([len(c) for c in boxes]))
        binding=sum(sum(pop)>staff[k]+1e-8 for pop in product(*boxes))
        pool_rows+=total//combinations*binding
    return total*int(np.count_nonzero(staff[pool]>0)),class_rows+pool_rows


def build_layout(instance,staffing):
    p=instance["parameters"];m,r=p["m"],p["r"]
    cls,pool=network(instance)
    staff=np.asarray(staffing,dtype=float)
    if staff.shape!=(r,) or not np.all(np.isfinite(staff)) or min(staff)<=0:
        raise ValueError("Every service pool in the decision table must have positive staffing")
    target=target_for(instance)
    cdfs=design_quantiles(instance)
    radices=np.ones(m,dtype=np.int32)
    for _ in range(1000):
        cuts=[make_floors(v,int(n)) for v,n in zip(cdfs,radices)]
        columns,rows=active_counts(cuts,staff,m,r,cls,pool)
        if min(columns,rows)>=target:
            break
        # Balance the resolution among observed classes; give busier populations the finer partition first.
        eligible=np.flatnonzero(radices==radices.min())
        i=max(eligible,key=lambda h:np.searchsorted(cdfs[h],.5))
        radices[i]+=1
    else:raise ValueError("The requested policy grid exceeds the registered design range")
    block_count=int(np.prod(radices))
    thresholds=np.full((m,max(radices)),-1,dtype=np.int32)
    caps=np.empty((block_count,m),dtype=np.int32)
    for i,v in enumerate(cuts):
        thresholds[i,:len(v)]=v
        stride=int(np.prod(radices[i+1:],dtype=np.int64))
        caps[:,i]=np.tile(np.repeat(v,stride),block_count//(len(v)*stride))
    return thresholds,radices,caps



def coefficient_rows(instance,table):
    p=instance["parameters"];m,r=p["m"],p["r"]
    cls,pool=network(instance)
    ell=len(cls);caps=np.asarray(table["class_caps"]);staff=np.asarray(table["staffing"])
    blocks=len(caps)
    incident=[np.flatnonzero(cls==i) for i in range(m)]+[np.flatnonzero(pool==k) for k in range(r)]
    if any(not len(v) for v in incident):
        raise ValueError("Found an empty row in the registered positive network")
    # CSR columns are contiguous across a bucket, including its full set of network activities.
    within=np.concatenate(incident).astype(np.int32)
    base=(np.arange(blocks,dtype=np.int32)*ell)[:,None]
    indices=(base+within[None,:]).ravel()
    rowptr=np.empty(blocks*(m+r)+1,dtype=np.int32);rowptr[0]=0
    np.cumsum(np.tile([len(v) for v in incident],blocks),out=rowptr[1:])
    rhs=np.empty((blocks,m+r),dtype=np.float64);rhs[:,:m]=caps;rhs[:,m:]=staff
    return rowptr,indices,rhs.ravel()


def write_matrix(folder,instance,table):
    """Serialize the very block LP whose optimizer is supplied by policy_fit; certify the expanded coefficients."""
    p=instance["parameters"];m,r,ell=p["m"],p["r"],p["ell"]
    folder=Path(folder);folder.mkdir(parents=True,exist_ok=True)
    ptr,ix,rhs=coefficient_rows(instance,table)
    blocks=len(table["class_caps"])
    shape=np.asarray([blocks*(m+r),blocks*ell],dtype=np.int64)
    reward=np.asarray(table["reward_ticks"])
    if reward.shape!=(blocks,ell) or not np.issubdtype(reward.dtype,np.integer):
        raise ValueError("Missing integer reward for an activity column")
    name=folder/"dispatch_matrix.npz";temporary=name.with_suffix(".partial")
    with temporary.open("wb") as stream:
        np.savez_compressed(stream,format=np.asarray(b"csr"),shape=shape,data=np.ones(len(ix),dtype=np.uint8),
                            indices=ix,indptr=ptr,rhs=rhs,objective_ticks=reward.ravel(),
                            price_scale=np.asarray(table["price_scale"],dtype=np.int64),
                            sense=np.asarray("maximize"),column_lower_bound=np.asarray(0))
    temporary.replace(name)
    return verify_matrix(folder,instance,table)


def verify_matrix(folder,instance,table):
    p=instance["parameters"];m,r,ell=p["m"],p["r"],p["ell"]
    cls,pool=network(instance)
    with np.load(Path(folder)/"dispatch_matrix.npz",allow_pickle=False) as rec:
        if rec["format"].item()!=b"csr" or rec["sense"].item()!="maximize" or rec["column_lower_bound"].item()!=0:
            raise ValueError("Incorrect matrix metadata")
        shape=tuple(int(v) for v in rec["shape"])
        data,idx,ptr=rec["data"],rec["indices"],rec["indptr"]
        rhs,reward=rec["rhs"],rec["objective_ticks"]
        scale=int(rec["price_scale"])
    rad=np.asarray(table["radices"]);thresholds=np.asarray(table["thresholds"])
    for i,n in enumerate(rad):
        if n<1 or thresholds[i,0]<=0 or np.any(np.diff(thresholds[i,:n])<=0) or np.any(thresholds[i,n:]!=-1):
            raise ValueError("Invalid observed-population cutpoints")
    caps=np.asarray(table["class_caps"]);staff=np.asarray(table["staffing"])
    S=int(np.prod(rad,dtype=np.int64))
    if len(rad)!=m or caps.shape!=(S,m) or shape!=(S*(m+r),S*ell) or rhs.shape!=(shape[0],):
        raise ValueError("Matrix and independently decoded model dimensions differ")
    if len(staff)!=r or not np.all(np.isfinite(staff)) or np.any(staff<=0) or not np.array_equal(reward,table["reward_ticks"].ravel()) or int(table["price_scale"])!=scale or scale<=0:
        raise ValueError("Bad staffing or objective")
    if len(idx)!=2*S*ell or len(ptr)!=shape[0]+1 or ptr[0]!=0 or ptr[-1]!=len(idx) or len(data)!=len(idx) or not np.all(data==1):
        raise ValueError("Bad sparse coefficient arrays")
    # Independent construction by column incidence: every variable must appear once in its own
    # class row, once in its own pool row, with no cross-bucket coefficient or duplicate column.
    specdeg=np.r_[np.bincount(cls,minlength=m),np.bincount(pool,minlength=r)].astype(np.int32)
    if not np.all(np.diff(ptr).reshape(S,m+r)==specdeg):
        raise ValueError("Missing or extra incidence term")
    irr_class=irr_pool=0
    rh=rhs.reshape(S,m+r)
    for offset in range(0,S,8192):
        end=min(S,offset+8192)
        ids=np.arange(offset,end,dtype=np.int32)
        true_caps=np.empty((len(ids),m),dtype=np.float64)
        rem=ids.copy()
        for i in range(m-1,-1,-1):
            true_caps[:,i]=thresholds[i,rem%rad[i]];rem//=rad[i]
        if not np.array_equal(rh[offset:end,:m],true_caps) or not np.array_equal(caps[offset:end],true_caps):
            raise ValueError("Bucket RHS does not match mixed-radix population definitions")
        if not np.all(rh[offset:end,m:]==staff):
            raise ValueError("Pool RHS differs from frozen staffing")
        for endpoint in range(m+r):
            if endpoint<m:
                incident=np.flatnonzero(cls==endpoint)
                irr_class+=int(np.count_nonzero(true_caps[:,endpoint]+1e-8 < staff[pool[incident]].sum()))
            else:
                k=endpoint-m
                incident=np.flatnonzero(pool==k)
                irr_pool+=int(np.count_nonzero(staff[k]+1e-8 < true_caps[:,cls[incident]].sum(axis=1)))
            start=ptr[ids*(m+r)+endpoint]
            actual=idx[start[:,None]+np.arange(len(incident))[None,:]]
            if not np.all(actual==ell*ids[:,None]+incident[None,:]):
                raise ValueError("CSR row fails class or pool incidence check")
    A=csr_matrix((data,idx,ptr),shape=shape)
    x=np.asarray(table["allocations"])
    if x.shape!=(S,ell) or not np.all(np.isfinite(x)) or np.any(x<0):
        raise ValueError("Column solution is outside nonnegative domain")
    if not np.issubdtype(reward.dtype,np.integer):
        raise ValueError("Objective must use tick coefficients")
    uc,up=np.asarray(table["dual_class_ticks"]),np.asarray(table["dual_pool_ticks"])
    if uc.shape!=(S,m) or up.shape!=(S,r) or not all(np.issubdtype(v.dtype,np.integer) and np.all(v>=0) for v in (uc,up)):
        raise ValueError("Missing valid nonnegative row prices")
    y=np.concatenate((uc,up),axis=1).ravel().astype(np.int64)
    if np.max(y,initial=0)>=2**60 or np.max(np.abs(reward.astype(np.float64)),initial=0)>=2**60:
        raise ValueError("Dual or objective coefficients require wider arithmetic")
    dual=A.T@y-reward
    if np.any(dual<0):
        raise ValueError("Stored objective and row prices violate dual feasibility")
    slack=rhs-(A@x.ravel())
    if np.any(slack<0) or np.any((y>0)&(slack!=0)) or np.any((dual!=0)&(x.ravel()>0)):
        raise ValueError("Explicit primal or complementary-slackness certificate mismatch")
    # All effective staffing/dispatch coefficients in the registered LP are dyadic. Verify that
    # the operations above are exactly representable, to allow an equality certificate.
    denominators=[float(v).as_integer_ratio()[1] for v in staff]
    quantum=max(denominators)
    if max(staff.max(),caps.max(),x.max())*quantum*max(specdeg)>=2**52 or not np.all(x*quantum==np.floor(x*quantum)):
        raise ValueError("Primal equality certificate requires exact common dyadic units")
    target=target_for(instance)
    if min(shape[1],irr_class+irr_pool)<target:
        raise ValueError("Too few truly variable controls or individually nonredundant structural rows")
    return dict(variables=shape[1],constraints=shape[0],nonredundant_constraints=irr_class+irr_pool,
                effective_variables=shape[1],nonzeros=int(A.nnz),buckets=S,class_rows=S*m,pool_rows=S*r,
                nonredundant_class_rows=irr_class,nonredundant_pool_rows=irr_pool,target=target,
                max_primal_violation=max(0.,float(-np.min(slack))),min_dual_slack_ticks=int(np.min(dual)),
                local_step_certified=True,allocation_unit_denominator=quantum,price_scale=scale)



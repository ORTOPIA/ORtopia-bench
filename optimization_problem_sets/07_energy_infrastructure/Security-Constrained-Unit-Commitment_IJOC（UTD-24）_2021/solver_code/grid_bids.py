def memory_settings():
    """Reserve 20% of currently available physical and commit memory for other allocations."""
    import os
    if os.name == 'nt':
        import ctypes
        class Status(ctypes.Structure):
            _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32)] + [(name,ctypes.c_uint64) for name in
                       ('total_physical','available_physical','total_commit','available_commit','total_virtual','available_virtual','reserved')]
        status=Status();status.length=ctypes.sizeof(Status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        physical,commit=status.available_physical,status.available_commit
    else:
        import psutil
        physical=psutil.virtual_memory().available
        commit=physical+psutil.swap_memory().free
    usable=min(physical,commit)/1e9
    if usable<1.0:
        raise MemoryError('Less than 1 GB available for this model and the host')
    limit=0.80*usable
    return dict(available_physical_gb=physical/1e9,available_commit_gb=commit/1e9,
                soft_mem_limit_gb=limit,reserve_fraction=0.20)

"""One native 24-hour commitment day, all reserve and transfer limits, and finely resolved generator bids."""
def grid_expand(template,day,parts,rng,spread):
    import copy,numpy as np
    if parts<1 or not 1<=day<=len(template['daily_blocks']):raise ValueError('Select one native day and a positive number of bid steps')
    d=copy.deepcopy(template);T=template['daily_blocks'][day-1];d['T']=T;d['daily_blocks']=[T];d['d_bt']={b:{t:row[t] for t in T} for b,row in d['d_bt'].items()};d['R_t']={t:d['R_t'][t] for t in T};old=d['K'];new=[f'{k}_{j+1}' for k in old for j in range(parts)];f0=dict(d['c_g^0']);d['c_g^0']={g:c*rng.uniform(1-spread,1+spread) for g,c in f0.items()};d['P_g^max']={g:v*rng.uniform(1.04,1.20) for g,v in d['P_g^max'].items()};mid=(np.arange(parts)+.5)/parts*2-1
    for g in d['G']:
        c=np.array([d['c_g^k'][g][k] for k in old]);vol=[d['P_g^k'][g][k] for k in old];width=[]
        for ck in c:
            diff=abs(c-ck);gap=diff[diff>1e-12].min(initial=max(.01,.05*ck));width.append(.40*min(gap,max(.01,.05*ck)))
        d['c_g^k'][g]=dict(zip(new,(c[:,None]+np.array(width)[:,None]*mid).ravel().tolist()));d['P_g^k'][g]=dict(zip(new,np.repeat(np.array(vol)/parts,parts).tolist()))
    d['K']=new;d['marginal_bid_resolution']=dict(source_day=day,parts_per_original_band=parts,method='Equal MW increments with distinct marginal prices centered on each original band, preserving its total volume and weighted average price.');return d

def grid_data(d):
    import numpy as np
    G,T,K,B,L=(d[k] for k in ('G','T','K','B','L'));bn={g:j for j,b in enumerate(B) for g in d['G_b'][b]}
    def vec(k):return np.array([d[k][g] for g in G],float)
    def mat(k):return np.array([[d[k][g][p] for p in K] for g in G],float)
    dc=d['\u03b4_lb^c'];db=d['\u03b4_lb^0'];delta=np.array([[db[l][b] for b in B] for l in L]+[[dc[c][l][b] for b in B] for c in L for l in L]);f=np.array([d['F_l^0'][l] for l in L]+[d['F_l^c'][l][c] for c in L for l in L]);return dict(d=d,G=len(G),T=len(T),K=len(K),B=len(B),genbus=np.array([bn[g] for g in G]),loads=np.array([[d['d_bt'][b][t] for t in T] for b in B]),R=np.array([d['R_t'][t] for t in T]),cf=vec('c_g^0'),startup=vec('c_g^S'),c=mat('c_g^k'),bid=mat('P_g^k'),M=vec('P_g^max'),m=vec('P_g^min'),ru=vec('RU_g'),rd=vec('RD_g'),ut=vec('UT_g').astype(int),dt=vec('DT_g').astype(int),delta=delta,line=f)

def grid_layout(b):
    import numpy as np
    ix={};off=0
    for k,sh in [(x,(b['G'],b['T'])) for x in ('x','z','w','y','r')]+[('segment',(b['G'],b['T'],b['K']))]:
        n=int(np.prod(sh));ix[k]=np.arange(off,off+n,dtype=np.int32).reshape(sh);off+=n
    return ix,off

def grid_head(b,g,t,kind,mm):
    ru=b['ru'][g];rd=b['rd'][g]
    if kind=='last':return mm-ru,0
    if kind=='long':return mm-ru,mm-rd
    if kind=='start':return mm-ru,max(ru-rd,0)
    return max(rd-ru,0),mm-rd

def grid_headroom(b,a):
    import numpy as np
    x,z,w,y,r=[a[k] for k in ('x','z','w','y','r')];M=b['M'][:,None];ru=b['ru'][:,None];rd=b['rd'][:,None];nxt=w[:,1:];data=[]
    modes=[('long',b['ut']>1,M-ru,M-rd,1,1),('start',b['ut']==1,M-ru,np.maximum(ru-rd,0),1,0),('stop',b['ut']==1,np.maximum(rd-ru,0),M-rd,0,1)]
    for tag,mask,hz,hw,sz,sw in modes:
        if not np.any(mask):continue
        slack=(M*x[:,:-1]-hz*z[:,:-1]-hw*nxt-y[:,:-1]-r[:,:-1])[mask];slope=(M*(x[:,:-1]-sz*z[:,:-1]-sw*nxt))[mask];data.append((tag,np.flatnonzero(mask),np.arange(b['T']-1),slack,slope))
    data.append(('last',np.arange(b['G']),np.array([b['T']-1]),M*x[:,-1:]-(M-ru)*z[:,-1:]-y[:,-1:]-r[:,-1:], M*(x[:,-1:]-z[:,-1:])));return data

def grid_read(d,b,sol):
    import numpy as np
    ix,_=grid_layout(b);dv=sol.get('decision_values',sol.get('variables'))
    if dv is None and 'variable_names' in sol and 'values' in sol:dv=dict(zip(sol['variable_names'],sol['values']))
    a={}
    if dv is not None:
        for k in ('x','z','w','y','r'):a[k]=np.array([[dv[f'{k}_{g}_{t}'] for t in d['T']] for g in d['G']],float)
        a['segment']=np.array([[[dv[f'y_{g}_{t}_{j}'] for j in d['K']] for t in d['T']] for g in d['G']],float)
    elif 'grid_commitment' in sol:
        for k,idx in ix.items():
            v=sol['grid_commitment'][k]
            if isinstance(v,dict):
                if set(v)!={'size','indices','values'} or v['size']!=idx.size:raise ValueError('Invalid stored SCUC array')
                j=np.asarray(v['indices']);val=np.asarray(v['values'],float)
                if j.shape!=val.shape or j.ndim!=1 or (j.size and (j.dtype.kind not in 'iu' or j.min()<0 or j.max()>=idx.size or len(np.unique(j))!=len(j))):raise ValueError('Malformed SCUC sparse vector')
                z=np.zeros(idx.size);z[j.astype(int)]=val;v=z.reshape(idx.shape)
            a[k]=np.asarray(v,float)
    else:
        old=sol['cases'][0] if 'cases' in sol else sol
        for k in ('x','z','w','y','r'):a[k]=np.array([[old[k+'_gt'][f'{g},{t}'] for t in d['T']] for g in d['G']],float)
        a['segment']=np.array([[[old['y_gt^k'][f'{g},{t},{j}'] for j in d['K']] for t in d['T']] for g in d['G']],float)
    if any(v.shape!=ix[k].shape or not np.isfinite(v).all() for k,v in a.items()):raise ValueError('Invalid SCUC decisions')
    return a

def grid_cost(b,a):
    import numpy as np
    return (b['cf'][:,None]*a['x']+b['startup'][:,None]*a['z']+(a['segment']*b['c'][:,None,:]).sum(2)).sum(1)

def grid_check(d,sol):
    import math,numpy as np
    b=grid_data(d);a=grid_read(d,b,sol);x,z,w,y,r,s=(a[k] for k in ('x','z','w','y','r','segment'));bs=b['genbus'];injection=np.zeros_like(b['loads'],float);np.add.at(injection,bs,y);injection-=b['loads'];bad={};peak=0.;nr=0
    def ck(k,vals,count=True):
        nonlocal peak,nr
        v=np.asarray(vals);worst=float(v.max(initial=0));peak=max(peak,worst)
        if worst>1e-5:bad[k]=worst
        if count:nr+=v.size
    for k,v in a.items():ck(k+'_lower',-v,False)
    for k in ('x','z','w'):ck(k+'_integrality',abs(a[k]-np.rint(a[k])),False);ck(k+'_upper',a[k]-1,False)
    ck('energy',abs(injection.sum(0)));ck('reserve',b['R']-r.sum(0));ck('no_initial_start',abs(z[:,0]));ck('no_initial_stop',abs(w[:,0]));ck('output',abs(y-b['m'][:,None]*x-s.sum(2)));ck('bid_cap',s-b['bid'][:,None,:])
    for name,g,t,slack,_ in grid_headroom(b,a):ck('headroom_'+name,-slack)
    ck('ramp_up',np.diff(y,axis=1)-b['ru'][:,None]);ck('ramp_down',-np.diff(y,axis=1)-b['rd'][:,None]);ck('commitment_transition',abs(np.diff(x,axis=1)-z[:,1:]+w[:,1:]))
    for t in range(b["T"]):
        for duration in np.unique(b["ut"]):
            g=np.flatnonzero(b["ut"]==duration)
            ck("min_up",z[g,max(0,t-duration+1):t+1].sum(1)-x[g,t])
        for duration in np.unique(b["dt"]):
            g=np.flatnonzero(b["dt"]==duration)
            ck("min_down",z[g,max(0,t-duration+1):t+1].sum(1)+x[g,max(0,t-duration)]-1)
    f=b['delta']@injection;ck('transfer_upper',f-b['line'][:,None]);ck('transfer_lower',-b['line'][:,None]-f);val=float(grid_cost(b,a).sum());old=sol['cases'][0] if 'cases' in sol else sol;reported=float(old.get('objective_value',old.get('objective')))
    if not math.isfinite(reported):raise ValueError('Nonfinite SCUC objective')
    ck('objective',abs(val-reported),False);return dict(passed=not bad,variables=grid_layout(b)[1],constraints=nr,max_violation=peak,violations=bad,objective_recomputed=val,method='All one-day unit, startup, shutdown, ramp, minimum-duration, bid tranche, shared load and reserve, both strengthening inequalities, and all source transfer limits.')

def grid_sparse(b,lower=None,challenge=None,fix=None):
    import numpy as np
    from scipy import sparse
    ix,nv=grid_layout(b);x,z,w,y,r,seg=ix.values();G,T,B=b['G'],b['T'],b['B'];M=b['M'][:,None];pmin=b['m'][:,None];ru=b['ru'][:,None];rd=b['rd'][:,None];N=b['K'];sh=(G,T);bus=np.arange(nv,nv+B*T,dtype=np.int32).reshape(B,T);part=np.arange(nv+B*T,nv+B*T+G,dtype=np.int32);total=nv+B*T+G;rr=[];cc=[];vv=[];rhs=[];sense=[];off=0
    def row(shape,right,si,*terms):
        nonlocal off
        n=int(np.prod(shape));ids=np.arange(off,off+n,dtype=np.int32).reshape(shape);off+=n;rhs.append(np.broadcast_to(right,shape).ravel());sense.append(np.full(n,si,'S1'))
        for idx,val,*how in terms:
            rs=ids[how[1],:] if how and how[0]=='at' else ids[...,None] if how else ids;i,j,v=np.broadcast_arrays(rs,idx,val);rr.append(i.ravel());cc.append(j.ravel());vv.append(v.astype(float,copy=False).ravel())
    row((T,),b['loads'].sum(0),'=',(y.T,1,1));row((T,),b['R'],'>',(r.T,1,1));row((G,),0,'=',(z[:,0],1));row((G,),0,'=',(w[:,0],1));row(sh,0,'=',(y,1),(x,-pmin),(seg,-1,1));row(seg.shape,b['bid'][:,None,:],'<',(seg,1))
    for mask,hz,hw in [(b['ut']>1,M-ru,M-rd),(b['ut']==1,M-ru,np.maximum(ru-rd,0)),(b['ut']==1,np.maximum(rd-ru,0),M-rd)]:
        if np.any(mask):row((int(np.sum(mask)),T-1),0,'<',(y[mask,:-1],1),(r[mask,:-1],1),(x[mask,:-1],-M[mask]),(z[mask,:-1],hz[mask]),(w[mask,1:],hw[mask]))
    row((G,),0,'<',(y[:,-1],1),(r[:,-1],1),(x[:,-1],-M[:,0]),(z[:,-1],M[:,0]-ru[:,0]));row((G,T-1),ru,'<',(y[:,1:],1),(y[:,:-1],-1));row((G,T-1),rd,'<',(y[:,:-1],1),(y[:,1:],-1));row((G,T-1),0,'=',(x[:,1:],1),(x[:,:-1],-1),(z[:,1:],-1),(w[:,1:],1))
    for t in range(T):
        for duration in np.unique(b["ut"]):
            g=np.flatnonzero(b["ut"]==duration)
            row((len(g),),0,'<',(z[g,max(0,t-duration+1):t+1],1,1),(x[g,t],-1))
        for duration in np.unique(b["dt"]):
            g=np.flatnonzero(b["dt"]==duration)
            row((len(g),),1,'<',(z[g,max(0,t-duration+1):t+1],1,1),(x[g,max(0,t-duration)],1))
    row((B,T),-b['loads'],'=',(bus,1),(y,-1,'at',b['genbus']))
    for line,delta in zip(b['line'],b['delta']):
        nonzero=np.flatnonzero(delta);row((T,),line,'<',(bus[nonzero].T,delta[nonzero],1));row((T,),-line,'>',(bus[nonzero].T,delta[nonzero],1))
    if challenge is None:
        row((G,),0,'=',(part,1),(x,-b['cf'][:,None],1),(z,-b['startup'][:,None],1),(seg.reshape(G,-1),-np.broadcast_to(b['c'][:,None,:],seg.shape).reshape(G,-1),1));row((1,),0,'=',(total,1),(part,-1,1))
    else:
        g,t,mode,current=challenge;cz,cw=grid_head(b,g,t,mode,current);ext=[(w[g,t+1],cw)] if t<T-1 else [];row((1,),0,'=',(total,1),(y[g,t],1),(r[g,t],1),(x[g,t],-current),(z[g,t],cz),*ext)
    c=np.zeros(total+1);c[-1]=1;lb=np.zeros(total+1);ub=np.full(total+1,np.inf);vt=np.full(total+1,b'C');vt[x]=vt[z]=vt[w]=b'B';ub[x]=ub[z]=ub[w]=1;lb[bus]=-np.inf;lb[part]=-np.inf;lb[-1]=-np.inf if lower is None else lower-1e-7
    if fix is not None:
        for k,j in ix.items():lb[j]=ub[j]=fix[k]
    A=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(off,total+1)).tocsc();return ix,A,np.concatenate(rhs),np.concatenate(sense),c,lb,ub,vt

def grid_native(b,env,seconds,warm=None,lower=None,challenge=None,fix=False,gap=1e-4):
    import numpy as np,gurobipy as gp,time
    end=time.monotonic()+seconds
    ix,A,rhs,sense,c,lb,ub,vt=grid_sparse(b,lower,challenge,warm if fix else None)
    with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(A.data,A.indices,A.indptr)) as model:
        del A,rhs,sense,lb,ub,vt
        if warm is not None:
            v=np.zeros(len(c));gs=b['G'];ts=b['T'];anc=len(c)-gs-b['B']*ts-1
            for k,j in ix.items():v[j]=warm[k]
            inj=-b['loads'].copy();np.add.at(inj,b['genbus'],warm['y']);v[anc:anc+inj.size]=inj.ravel()
            if challenge is None:
                costs=grid_cost(b,warm);v[-gs-1:-1]=costs;v[-1]=costs.sum()
            else:
                g,t,k,cap=challenge;cz,cw=grid_head(b,g,t,k,cap);v[-1]=cap*warm['x'][g,t]-cz*warm['z'][g,t]-warm['y'][g,t]-warm['r'][g,t]-(cw*warm['w'][g,t+1] if t<ts-1 else 0)
            model.setAttr('Start',v)
            if lower is not None and abs(v[-1]-lower)<=1e-4*max(1,abs(v[-1])):model.Params.Presolve=0
        model.Params.TimeLimit=max(0,end-time.monotonic())
        model.Params.MIPGap=gap;model.Params.FeasibilityTol=1e-8;model.Params.IntFeasTol=1e-8
        model.optimize()
        if not model.SolCount:raise ValueError('No primal for security-constrained commitment, status '+str(model.Status))
        v=np.asarray(model.getAttr('X'));sol={k:v[j] for k,j in ix.items()}
        return sol,model.ObjVal,model.ObjBound,dict(raw_status=model.Status,runtime=model.Runtime,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs),native_gap=model.MIPGap)


def grid_group(b,groups):
    """Aggregate adjacent price tranches with a certified per-committed-hour lower correction."""
    import numpy as np
    count=min(b['K'],groups);order=np.argsort(b['c'],axis=1,kind='stable')
    cap=np.take_along_axis(b['bid'],order,axis=1);price=np.take_along_axis(b['c'],order,axis=1)
    bid=[];cost=[];error=np.zeros(b['G'])
    for j in np.array_split(np.arange(b['K']),count):
        volume=cap[:,j].sum(1);average=(cap[:,j]*price[:,j]).sum(1)/volume
        # For fixed total generation cheapest bids fill by price. Only one group
        # can be partly used, and its chord error peaks at a native breakpoint.
        diff=np.cumsum(cap[:,j]*(average[:,None]-price[:,j]),axis=1)
        error=np.maximum(error,diff.max(1));bid.append(volume);cost.append(average)
    return dict(b,K=count,cf=b['cf']-error,bid=np.array(bid).T,c=np.array(cost).T),error


def grid_lift(b,warm):
    import numpy as np
    order=np.argsort(b['c'],axis=1,kind='stable');cap=np.take_along_axis(b['bid'],order,axis=1)
    need=np.maximum(0,warm['y']-b['m'][:,None]*warm['x']);starts=np.cumsum(cap,axis=1)-cap
    v=np.clip(need[:,:,None]-starts[:,None,:],0,cap[:,None,:])
    return dict(warm,segment=np.take_along_axis(v,np.argsort(order,axis=1)[:,None,:],axis=2))


def grid_reference(b,env,deadline,warm=None):
    import time
    best=warm;upper=float(grid_cost(b,best).sum()) if best is not None else float('inf')
    lower=None;results=[]
    for count,allowance in ((14,32),(56,42),(112,40)):
        coarse,err=grid_group(b,count);coarse_warm=grid_lift(coarse,best) if best is not None else None
        selected,cost,bound,meta=grid_native(coarse,env,max(1,min(allowance,deadline-time.monotonic())),coarse_warm,gap=1e-5)
        feasible=grid_lift(b,selected);real=float(grid_cost(b,feasible).sum())
        if real<upper:upper,best=real,feasible
        lower=bound if lower is None else max(bound,lower);results.append(dict(bid_groups=coarse['K'],lower_bound=bound,feasible_objective=real,max_chord_error=float(err.max()),**meta))
        if upper-lower<=8e-5*max(1,abs(upper)) or count>=b['K'] or time.monotonic()>=deadline-5:break
    return best,lower,results


def grid_encode(a):
    import numpy as np
    result={}
    for k,val in a.items():
        if k!='segment':
            result[k]=val.tolist()
            continue
        v=val.ravel();nz=np.flatnonzero(v)
        result[k]=dict(size=v.size,indices=nz.tolist(),values=v[nz].tolist())
    return result


def distributed_grid_input(prototype,devices,seed):
    import copy
    import numpy as np
    if devices<4:raise ValueError("Use at least four independently dispatchable devices.")
    base=copy.deepcopy(prototype);source=base["G"][0];keys=base["K"]
    scale=np.random.default_rng(seed).uniform(.65,1.35,devices);scale/=scale.sum()
    units=[f"{source}_DER_{j+1:06d}" for j in range(devices)]
    data=dict(base,G=[*units,*base["G"][1:]])
    data["G_b"]={b:[g for old in xs for g in (units if old==source else [old])] for b,xs in base["G_b"].items()}
    # Different nameplates at separately switchable premises, under the same
    # marginal tariff and the original unit technology's per-MW rates.
    for name in ("P_g^max","P_g^min","RU_g","RD_g","c_g^0","c_g^S"):
        a=base[name]
        data[name]={k:v for k,v in a.items() if k!=source}
        data[name].update({g:a[source]*float(f) for g,f in zip(units,scale)})
    for name in ("DT_g","UT_g","c_g^k"):
        a=base[name];data[name]={k:v for k,v in a.items() if k!=source}
        data[name].update({g:a[source] for g in units})
    data["P_g^k"]={k:v for k,v in base["P_g^k"].items() if k!=source}
    data["P_g^k"].update({g:{key:float(f)*base["P_g^k"][source][key] for key in keys} for g,f in zip(units,scale)})
    data["distributed_generator_fleet"]=dict(model_variant="coupled_extension",parent=source,devices=devices,
             rating_seed=seed,source_generator_count=len(base["G"]),source_nameplate_mw=base["P_g^max"][source],
             source_costs_and_equipment={key:base[key][source] for key in ("P_g^max","P_g^min","RU_g","RD_g","c_g^0","c_g^S","DT_g","UT_g","c_g^k","P_g^k")},
             placement=next(b for b,xs in base["G_b"].items() if source in xs),
             choice="Independent electrical commitment, dispatch and reserve of distributed physical devices. One connected security-constrained 24-hour network shares every MWh, reserve obligation and contingency limit.")
    return data


def distributed_prototype(data):
    import numpy as np
    info=data["distributed_generator_fleet"];N=info["devices"];g0=info["parent"];labels=data["G"][:N]
    if len(set(labels))!=N or info["placement"] not in data["G_b"]:raise ValueError("Invalid physical device axis")
    source=info["source_costs_and_equipment"]
    factors=np.array([data["P_g^max"][g]/source["P_g^max"] for g in labels])
    if factors.min()<=0 or abs(factors.sum()-1)>1e-10 or len(np.unique(factors))!=N:
        raise ValueError("Distinct rated physical capacities do not sum to the original nameplate.")
    if not set(labels).issubset(data["G_b"][info["placement"]]):raise ValueError("Distributed resources moved to a different network bus.")
    # Certify the exact weighted aggregation used by the solver lower bound.
    for key in ("P_g^min","RU_g","RD_g","c_g^0","c_g^S"):
        if not np.allclose([data[key][g] for g in labels],source[key]*factors,rtol=1e-10,atol=1e-12):raise ValueError("Inconsistent normalized plant data: "+key)
    for key in ("UT_g","DT_g","c_g^k"):
        if any(data[key][g]!=source[key] for g in labels):raise ValueError("Inconsistent plant technology: "+key)
    for k in data["K"]:
        if not np.allclose([data["P_g^k"][g][k] for g in labels],source["P_g^k"][k]*factors,rtol=1e-10,atol=1e-12):raise ValueError("A device offer width is inconsistent.")
    bases=data["G"][N:]
    base=dict(data,G=[g0,*bases])
    indices=set(labels)
    base["G_b"]={b:([g0] if b==info["placement"] else [])+[g for g in gs if g not in indices] for b,gs in data["G_b"].items()}
    for key,val in source.items():base[key]={g0:val,**{g:data[key][g] for g in bases}}
    base.pop("distributed_generator_fleet")
    return base,factors


def distributed_aggregate(b,env,deadline,margin=0.):
    import time
    import numpy as np
    from scipy import sparse
    import gurobipy as gp
    ix,A,rhs,sense,c,lb,ub,vt=grid_sparse(b)
    for family in ("x","z","w"):vt[ix[family][0]]=b"C"
    if margin:
        # Prove the existence of a dispatch that survives the removal of
        # whichever small device is selected. These conditions apply solely
        # to a second feasibility witness, never to the main optimization.
        n=b["T"];x,z,w,y,r=(ix[name][0] for name in ("x","z","w","y","r"))
        lb[x]=ub[x]=1;lb[z]=ub[z]=lb[w]=ub[w]=0
        lb[y]=(1+margin)*b["m"][0];ub[y]=(1-margin)*(b["m"][0]+b["bid"][0].sum())
        lb[r]=1.
        rr=np.r_[np.arange(n),np.arange(n),n+np.arange(n-1),n+np.arange(n-1),2*n-1+np.arange(n-1),2*n-1+np.arange(n-1)]
        cc=np.r_[y,r,y[1:],y[:-1],y[1:],y[:-1]]
        coeff=np.r_[np.ones(3*n-1),-np.ones(n-1),-np.ones(n-1),np.ones(n-1)]
        cut=sparse.coo_matrix((coeff,(rr,cc)),shape=(3*n-2,len(c))).tocsc()
        A=sparse.vstack((A,cut),format="csc");sense=np.r_[sense,np.full(3*n-2,b"<")]
        rhs=np.r_[rhs,np.full(n,(1-margin)*b["M"][0]),np.full(n-1,(1-margin)*b["ru"][0]),np.full(n-1,(1-margin)*b["rd"][0])]
    with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,
            constr_csc=(A.data,A.indices,A.indptr)) as model:
        model.Params.TimeLimit=max(.01,min(120,deadline-time.monotonic()-20));model.Params.MIPGap=1e-7
        model.Params.FeasibilityTol=1e-9;model.Params.IntFeasTol=1e-8;model.optimize()
        if not model.SolCount:raise ValueError(("No joint aggregate grid solution",model.Status))
        v=np.array(model.getAttr("X"));p={name:v[j] for name,j in ix.items()}
        return p,float(model.ObjVal),float(model.ObjBound),dict(status=model.Status,runtime=model.Runtime,variables=model.NumVars,constraints=model.NumConstrs,
                        parent_fractional_commitment=p["x"][0].tolist(),parent_starts=p["z"][0].tolist(),parent_stops=p["w"][0].tolist())


def distributed_lift(b,proto,factors,special=None,cycle=False):
    import numpy as np
    n=len(factors)
    result={}
    for name in ("x","z","w","y","r"):
        base=proto[name];head=np.broadcast_to(base[0],(n,b["T"])).copy()
        if name in ("y","r"):head*=factors[:,None]
        result[name]=np.concatenate((head,base[1:]))
    if special is not None:
        j=special;t=b["T"];online=np.zeros(t)
        # This independently switched generator starts after eight periods
        # and stops again after twelve. The original minimum up/down, start
        # and shutdown ramp equations are validated for this actual cycle.
        if cycle:online[8:20]=1.
        result["x"][j]=online;result["z"][j]=np.maximum(np.diff(online,prepend=0),0);result["w"][j]=np.maximum(-np.diff(online,prepend=0),0)
        own={"y":b["m"][j]*online,"r":np.zeros(t)}
        for name in ("y","r"):
            remaining=proto[name][0]-own[name]
            result[name][:n]=factors[:,None]/(1-factors[j])*remaining[None,:]
            result[name][j]=own[name]
    return grid_lift(b,result)


def distributed_validate_cases(data,base,b,small,weights,env,deadline):
    import numpy as np
    # A minimum 0.5% interior margin is greater than any actual device share.
    space=max(.005,4*float(weights.max()))
    witness,_,_,meta=distributed_aggregate(small,env,deadline,margin=space)
    if not (witness["x"][0]>.99999).all():raise ValueError("Reference cluster is not all-day online")
    actual=[]
    j=int(np.argmax(weights))
    for selected,cycle in ((None,False),(j,False),(j,True)):
        a=distributed_lift(b,witness,weights,selected,cycle)
        cost=float(grid_cost(b,a).sum())
        report=grid_check(data,dict(grid_commitment=grid_encode(a),objective_value=cost))
        if not report["passed"]:raise ValueError(("Alternating physical device choices violate original equations",report))
        actual.append(report["max_violation"])
    # The loss of a smaller all-day device requires a weakly smaller
    # proportional reallocation than the explicitly tested largest device.
    return dict(direct_variables_lower_bound=3*len(weights)*b["T"],direct_family="Independent physical unit commitment, dispatch and reserve (x,y,r)",
                simultaneously_checked=["all online","largest physical device off all day","largest physical device starts in hour 9 and shuts down in hour 21"],
                max_original_violations=actual,max_nameplate_share=weights[j],reference_capacity_margin=space,
                min_positive_device_MW=float(weights.min()*min(witness["y"][0].min(),witness["r"][0].min())),
                cluster_nameplate_MW=float(b["M"][:len(weights)].sum()),source_nameplate_MW=small["M"][0],
                actual_distinct_ratings=len(np.unique(b["M"][:len(weights)])),min_device_rating_MW=float(b["M"][:len(weights)].min()),
                max_device_rating_MW=float(b["M"][:len(weights)].max()),test_solver=meta,
                proof="Any one device may be off for the entire day. The other units at the same bus absorb its dispatch and reserve in proportion to their ratings. Commitment is constant, min-run and rest rules hold, the strict normalized ramp and capacity margins exceed the largest individual share. Nodal injections, system reserve and every contingency flow stay exactly the same.")


def distributed_grid_solve(data,limit=3600,calibrate=False,devices=None,seed=None):
    import os,time
    import numpy as np
    import gurobipy as gp
    begin=time.monotonic()
    deadline=min(begin+min(limit,3600),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    audit={}
    if devices is not None:
        prototype,source_solution,audit=grid_solve(data,limit=min(220,deadline-time.monotonic()-45),calibrate=True)
        data=distributed_grid_input(prototype,devices,seed)
    base,weights=distributed_prototype(data);small=grid_data(base);b=grid_data(data)
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",1);env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"])
        if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
        env.start()
        relaxed,value,bound,certificate=distributed_aggregate(small,env,deadline)
        bit=max(float(np.abs(relaxed[k][0]-np.rint(relaxed[k][0])).max()) for k in ("x","z","w"))
        if bit>1e-7:
            # The aggregate remains a valid lower bound. Get an independent
            # integer on/off prototype for a feasible native fleet warm start.
            relaxed,_,_,_=grid_native(small,env,min(120,deadline-time.monotonic()-30),gap=1e-7)
        for name in ("x","z","w"):relaxed[name]=np.rint(relaxed[name])
        warm=distributed_lift(b,relaxed,weights)
        a,val,native_bound,md=grid_native(b,env,max(0.,deadline-time.monotonic()-90),warm,bound)
        direct=distributed_validate_cases(data,base,b,small,weights,env,deadline)
    val=float(grid_cost(b,a).sum());lower=max(bound,native_bound)
    objective=dict(status="optimal" if md["raw_status"]==2 and val-lower<=1e-4*max(1.,abs(val)) else "feasible_not_proven_optimal",
            objective_value=val,best_bound=lower,mip_gap=max(0.,val-lower)/max(1.,abs(val)),grid_commitment=grid_encode(a),solver_metadata=md,
            optimality_certificate=dict(aggregate=certificate,aggregate_lower_bound=bound,aggregate_relaxed_objective=value,
                 maximum_commitment_fractionality=bit,model_variant="coupled_extension",direct_decision_certificate=direct,
                 method="Rating-weighted sums of original device commitment/start/stop indicators satisfy the normalized parent equations with fractional unit state. All MW dispatch, reserve and bid-tranche quantities add at the same bus and carry exactly the same objective. An integral parent trajectory decomposes back to all independent physical devices."))
    objective["validation"]=grid_check(data,objective)
    if not objective["validation"]["passed"]:raise ValueError(objective["validation"])
    md.update(solve_wall_seconds=time.monotonic()-begin,total_solve_limit_seconds=limit,host_memory=mem)
    audit.update(direct_decision_certificate=direct,model_variant="coupled_extension",source_nameplate_MW=small["M"][0],retained_source_units=small["G"]-1,
                 total_devices=b["G"],parent_site_generators=len(weights),source_units=small["G"])
    return data,objective,audit


def grid_solve(data,limit=3600,calibrate=False):
    if data.get('distributed_generator_fleet'):return distributed_grid_solve(data,limit)
    import gurobipy as gp,numpy as np,time,os
    limit=min(3600.,float(limit));deadline=time.monotonic()+limit;mem=memory_settings();b=grid_data(data);audit={}
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',int(bool(os.getenv('BENCHMARK_SOLVER_LOG'))))
        if os.getenv('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.setParam('Threads',2);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb']);env.start()
        witness,lower,history=grid_reference(b,env,min(deadline-30,time.monotonic()+120))
        if calibrate:
            witness,reference_cost,ref_bound,ref_meta=grid_native(b,env,max(1,min(90,deadline-time.monotonic()-25)),witness,lower)
            lower=max(lower,ref_bound)
            choices=[]
            for mode,genes,times,slacks,slopes in grid_headroom(b,witness):
                valid=(slopes>1e-7)&(slacks>=-1e-6)
                for i,t in np.argwhere(valid):
                    choices.append((max(0.,slacks[i,t])/slopes[i,t],int(genes[i]),int(times[t]),mode))
            if not choices:raise ValueError('P_g^max has no tightening effect')
            distance,g,t,mode=min(choices);factor=float(1.-distance)
            if not .0001<factor<=1:raise ValueError('Degenerate capacity factor')
            def adjusted(scale):
                return dict(data,**{'P_g^max':{i:v*scale for i,v in data['P_g^max'].items()}})
            final=adjusted(factor);bc=grid_data(final);loose=adjusted(4*factor);bl=grid_data(loose)
            def score(b,a):return float(grid_cost(b,a).sum())
            val=score(bc,witness);verified=grid_check(final,dict(grid_commitment=grid_encode(witness),objective_value=val))
            if not verified['passed']:raise ValueError(('Capacity witness failed',verified))
            _,_,_,locked=grid_native(bc,env,max(1,min(40,deadline-time.monotonic()-25)),witness,val,fix=True)
            ci=(g,t,mode,bc['M'][g])
            # Reserve only enters an aggregate lower bound and the local headroom
            # upper bounds. Raise it up to the tightest relaxed original row.
            challenger={k:a.copy() if k=='r' else a for k,a in witness.items()};slacks=[]
            for label,genes,ts,available,_ in grid_headroom(bl,witness):
                if g in genes and t in ts:
                    slacks.append(max(0.,float(available[np.where(genes==g)[0][0],np.where(ts==t)[0][0]])))
            challenger['r'][g,t]+=min(slacks);violation=min(slacks)
            # For this auxiliary objective a single bid group per generator is
            # exact. Every grouped output can be disaggregated up to the sum of
            # its bid capacities. Bid prices do not enter the headroom objective.
            blended,_=grid_group(bl,1)
            trial,_,auxbound,auxiliary=grid_native(blended,env,min(40,max(1,deadline-time.monotonic()-25)),grid_lift(blended,challenger),challenge=ci)
            challenger=grid_lift(bl,trial)
            challenger,_,_,challenge=grid_native(bl,env,min(60,max(1,deadline-time.monotonic()-25)),challenger,auxbound,challenge=ci)
            actual=grid_check(loose,dict(grid_commitment=grid_encode(challenger),objective_value=score(bl,challenger)))
            fail=grid_check(final,dict(grid_commitment=grid_encode(challenger),objective_value=score(bc,challenger)))
            if not actual['passed'] or fail['passed']:raise ValueError(('Capacity challenger inconclusive',actual,fail))
            data,b=final,bc
            # Tightening the selected physical capacities preserves the initial
            # lower bound because all affected Pmax slopes are nonnegative.
            witness,cal_bound,post=grid_reference(b,env,min(deadline-20,time.monotonic()+95),witness)
            lower=max(lower,cal_bound)
            audit=dict(witness_feasible=True,perturbation_rejected=True,physical_parameter='P_g^max',objective_parameter='c_g^0',
                       final_factor=factor,relaxed_factor=4*factor,selected_generator=data['G'][g],selected_period=data['T'][t],
                       selected_headroom=mode,reference_objective=val,witness_max_violation=verified['max_violation'],
                       relaxed_violation=fail['max_violation'],relaxed_challenger=grid_encode(challenger),challenger_test=challenge,
                       reference_bounds=history,calibrated_bounds=post,reference_solver=ref_meta,
                       fixed_witness_solver=locked,auxiliary_bound_solver=auxiliary)
        a,val,bound,md=grid_native(b,env,max(0.,deadline-time.monotonic()-5),witness,lower)
    md.update(total_solve_limit_seconds=limit,host_memory=mem)
    val=float(grid_cost(b,a).sum())
    sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=val,best_bound=bound,
             mip_gap=max(0,val-bound)/max(1.,abs(val)),grid_commitment=grid_encode(a),solver_metadata=md,
             optimality_certificate=dict(aggregate_lower_bound=lower,reference_bounds=history,method='Price-ordered bid groups give a lower commitment cost after subtracting the largest partly used bid-group chord error per committed generator-hour.'))
    sol['validation']=grid_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return data,sol,audit

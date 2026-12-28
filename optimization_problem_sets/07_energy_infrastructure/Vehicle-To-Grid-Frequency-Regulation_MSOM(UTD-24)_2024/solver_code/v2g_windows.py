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

"""Finite-window dual of the original single-vehicle V2G regulation LP."""
def v2g_data(d):
    import numpy as np
    K=d['K'];n=len(K);v=lambda key:np.asarray([d[key][k] for k in K],float)
    if not d.get('regulation_windows'):
        if any(d['I_k_l'][k][l]!=k for i,k in enumerate(K) for l in K[:i+1]) or any(d['hat_I_K_k'][k]!=k for k in K):raise ValueError('Unsupported uncertainty window')
    elif d['regulation_windows']!={'state_prefix':'through_current_period','terminal_length':1}:raise ValueError('Unsupported parameterized window')
    dt=d['delta_t'];g=d['gamma'];gg=d['hat_gamma'];ep=d['eta_plus'];em=d['eta_minus'];de=d['delta_eta']
    if not 0<g<=dt+1e-10 or not 0<gg<=dt+1e-10 or not np.isclose(de,1/em-ep) or de<=0 or d['X_K']['A']:raise ValueError('Unsupported regulation profile')
    return K,n,dt,g,gg,ep,em,de,v('d_k'),v('bar_y_k_plus'),v('bar_y_k_minus')

def v2g_lp(d):
    import numpy as np
    from scipy import sparse
    K,n,dt,g,gg,ep,em,de,draw,up,down=v2g_data(d);ids={};count=0
    for key in ('xb','xr','m','net','hp','hm'):
        ids[key]=np.arange(count,count+n,dtype=np.int32);count+=n
    z=count;nv=count+1;rr=[];cc=[];vv=[];rhs=[];sense=[];nr=0
    def row(num,b,s):
        nonlocal nr
        q=np.arange(nr,nr+num,dtype=np.int32);nr+=num;rhs.append(np.broadcast_to(b,(num,)).astype(float));sense.append(np.full(num,s));return q
    def term(a,b,c):
        x,y,v=np.broadcast_arrays(a,b,c);rr.append(x.ravel());cc.append(y.ravel());vv.append(v.ravel())
    xb,xr,m,state,hp,hm=ids.values()
    for coefficient,bound in [(1,up),(-1,down)]:
        r=row(n,bound,b'<');term(r,xr,1);term(r,xb,coefficient)
    r=row(n,0,b'<');term(r,xr,ep);term(r,m,-1);r=row(n,0,b'<');term(r,xr,1/em);term(r,xb,-de);term(r,m,-1)
    r=row(n,-dt*draw,b'=');term(r,state,1);term(r[1:],state[:-1],-1);term(r,xb,-dt*ep)
    for x,y,c in [(hp,xr,ep),(hm,m,1)]:
        r=row(n,0,b'<');term(r,y,c);term(r,x,-1);r=row(n-1,0,b'<');term(r,x[:-1],1);term(r,x[1:],-1)
    r=row(n,d['bar_y']-d['bar_y_0'],b'<');term(r,state,1);term(r,hp,g);r=row(n,d['underline_y_0']-d['underline_y'],b'<');term(r,state,-1);term(r,hm,g)
    if d['bar_y_0']>d['bar_y']+1e-8 or d['underline_y_0']<d['underline_y']-1e-8:raise ValueError('Invalid empty-prefix state')
    for key,fixed,arg,mult in [('N_plus',d['hat_bar_y_0'],xr,gg*ep),('N_minus',d['hat_underline_y_0'],m,-gg)]:
        for name in d[key]:
            slope=d['q_n'][name];z0=d['r_n'][name];r=row(1,-fixed*slope-z0,b'<');term(r,state[-1],slope);term(r,arg,slope*mult);term(r,z,-1)
    for key in d['N_zero']:r=row(1,-d['r_n'][key],b'<');term(r,z,-1)
    obj=np.zeros(nv);obj[xb]=d['c_K']['x_b'];obj[xr]=d['c_K']['x_r'];obj[z]=1;lb=np.zeros(nv);ub=np.full(nv,np.inf);lb[z]=-np.inf;lb[state]=-np.inf;lb[:2*n]=d['X_K']['lb'];ub[:2*n]=d['X_K']['ub']
    mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,nv)).tocsc()
    return mat,np.concatenate(rhs),np.concatenate(sense),obj,lb,ub,ids,z

def v2g_reference(d,target=None):
    import numpy as np
    from scipy.optimize import linprog
    mat,rhs,sense,obj,lb,ub,ids,z=v2g_lp(d);K,n,dt,g,gg,ep,*_=v2g_data(d);score=obj.copy()
    if target is not None:
        k,l=target;score[:]=0;score[ids['net'][k]]=-1;score[ids['xr'][l]]=-g*ep
    equal=sense==b'=';res=linprog(score,A_ub=mat[~equal],b_ub=rhs[~equal],A_eq=mat[equal],b_eq=rhs[equal],bounds=np.column_stack((lb,ub)),method='highs')
    if not res.success:raise ValueError('Regulation LP: '+res.message)
    x=res.x;xb=x[ids['xb']];xr=x[ids['xr']];m=np.maximum.reduce([np.zeros(n),ep*xr,xr/d['eta_minus']-d['delta_eta']*xb]);val=float(obj@x+d['c_K']['constant'])
    return dict(base=xb.tolist(),reserve=xr.tolist(),discharge_envelope=m.tolist(),terminal_epigraph=float(x[z]),encoding='minimum_window_dual'),val

def v2g_order(n,consolidated=False):
    import numpy as np
    ind={};p=0
    def axis(key,count):
        nonlocal p
        ind[key]=np.arange(p,p+count,dtype=np.int32);p+=count
    for key in ('xb','xr','m','lp','lm','tp','tm','net'):axis(key,n)
    axis('z',1);k,l=np.tril_indices(n);k=k.astype(np.int32);l=l.astype(np.int32)
    for key in ('Lp','Lm'):axis(key,len(k))
    for key in ('tailp','tailm'):axis(key,n if consolidated else len(k))
    return ind,k,l,p

def v2g_expand(d,payload,consolidated=False):
    import numpy as np
    K,n,dt,g,gg,ep,em,de,draw,*_=v2g_data(d);ind,k,l,nv=v2g_order(n,consolidated);x=np.zeros(nv);ki=np.arange(n) if consolidated else k
    if payload['encoding']=='minimum_window_dual':
        b=np.asarray(payload['base'],float);r=np.asarray(payload['reserve'],float);m=np.asarray(payload['discharge_envelope'],float)
        for item,v in [('xb',b),('xr',r),('m',m),('tp',ep*r),('tm',m),('tailp',np.maximum.accumulate(ep*r)[ki]),('tailm',np.maximum.accumulate(m)[ki]),('z',payload['terminal_epigraph']),('net',np.cumsum(dt*(ep*b-draw)))]:x[ind[item]]=v
    elif payload['encoding']=='full_suffix_dual':x=np.asarray(payload['values'],float)
    elif payload['encoding']=='end_of_prefix_dual':
        cmp,_,_,length=v2g_order(n,True);raw=np.asarray(payload['values'],float)
        if raw.shape!=(length,):raise ValueError('Incorrect common-prefix dual vector')
        for key,rect in ind.items():x[rect]=raw[cmp[key]][ki] if key in ('tailp','tailm') else raw[cmp[key]]
    else:raise ValueError('Unknown V2G decision encoding')
    return x

def v2g_matrix(d,consolidated=False):
    import numpy as np
    from scipy import sparse
    K,n,dt,g,gg,ep,em,de,draw,up,down=v2g_data(d);ix,k,l,nv=v2g_order(n,consolidated);xb,xr,m,lp,lm,tp,tm,state,z,LP,LM,tailp,tailm=ix.values();rs=[];cs=[];vs=[];rhs=[];sense=[];nr=0
    def row(n,b,s):
        nonlocal nr
        r=np.arange(nr,nr+n,dtype=np.int32);nr+=n;rhs.append(np.broadcast_to(b,(n,)).astype(float));sense.append(np.full(n,s));return r
    def term(r,c,v):
        a,b,dv=np.broadcast_arrays(r,c,v);rs.append(a.astype(np.int32,copy=False).ravel());cs.append(b.astype(np.int32,copy=False).ravel());vs.append(dv.astype(float,copy=False).ravel())
    for cc,b in [(1,up),(-1,down)]:
        r=row(n,b,b'<');term(r,xr,1);term(r,xb,cc)
    r=row(n,0,b'<');term(r,xr,ep);term(r,m,-1);r=row(n,0,b'<');term(r,xr,1/em);term(r,xb,-de);term(r,m,-1)
    r=row(n,-dt*draw,b'=');term(r,state,1);term(r[1:],state[:-1],-1);term(r,xb,-dt*ep)
    for sign,lam,tail,limit in [(1,LP,tailp,d['bar_y']-d['bar_y_0']),(-1,LM,tailm,d['underline_y_0']-d['underline_y'])]:
        r=row(1,limit,b'<');r=row(n,limit,b'<');term(r,state,sign);term(r[k],lam,dt);term(r,tail if consolidated else tail[l==0],g)
    for key,sg,fixed,lam,theta in [('N_plus',1,d['hat_bar_y_0'],lp,tp),('N_minus',-1,d['hat_underline_y_0'],lm,tm)]:
        for name in d[key]:
            q=d['q_n'][name];r=row(1,-q*fixed-d['r_n'][name],b'<');term(r,state[-1],q);term(r,lam,sg*q*dt);term(r,theta,sg*q*gg);term(r,z,-1)
    for name in d['N_zero']:r=row(1,-d['r_n'][name],b'<');term(r,z,-1)
    non=k!=l
    for lam,tl,y,c in [(LP,tailp,xr,ep),(LM,tailm,m,1)]:
        r=row(len(k),0,b'<');term(r,y[l],c);term(r,lam,-1);term(r,tl[k] if consolidated else tl,-1)
        if not consolidated:
            r=row(int(non.sum()),0,b'<');term(r,tl[non]+1,1);term(r,tl[non],-1)
    for lam,theta,y,c in [(lp,tp,xr,ep),(lm,tm,m,1)]:
        r=row(n,0,b'<');term(r,y,c);term(r,lam,-1);term(r,theta,-1)
    mat=sparse.coo_matrix((np.concatenate(vs),(np.concatenate(rs),np.concatenate(cs))),shape=(nr,nv)).tocsc();lb=np.zeros(nv);ub=np.full(nv,1e100);lb[state]=-1e100;lb[z]=-1e100;lb[:2*n]=d['X_K']['lb'];ub[:2*n]=d['X_K']['ub'];obj=np.zeros(nv);obj[xb]=d['c_K']['x_b'];obj[xr]=d['c_K']['x_r'];obj[z]=1
    return mat,np.concatenate(rhs),np.concatenate(sense),lb,ub,obj,ix,k,l

def v2g_named(d,vals):
    import numpy as np
    K,n,dt,g,gg,ep,em,de,draw,*_=v2g_data(d);ix,k,l,nv=v2g_order(n);x=np.zeros(nv)
    for key,pr in [('xb','x_b'),('xr','x_r'),('m','m'),('lp','lambda_plus'),('lm','lambda_minus'),('tp','theta_plus'),('tm','theta_minus')]:x[ix[key]]=[vals[f'{pr}_{i}'] for i in K]
    x[ix['z']]=vals['z'];x[ix['net']]=np.cumsum(dt*(ep*x[ix['xb']]-draw))
    for key,pr in [('Lp','Lambda_plus'),('Lm','Lambda_minus'),('tailp','Theta_plus'),('tailm','Theta_minus')]:
        v=np.asarray([vals[f'{pr}_{K[a]}_{K[b]}'] for a,b in zip(k,l)])
        if key.startswith('tail'):
            for i in range(n):
                start=i*(i+1)//2;v[start:start+i+1]=np.cumsum(v[start:start+i+1][::-1])[::-1]
        x[ix[key]]=v
    return x

def calendar_data(template, rng, spread, count):
    """Expand the baseline and reserve market of one vehicle across successive five-minute bids."""
    import copy
    import numpy as np

    if count < 8:
        raise ValueError('A continuous bid calendar requires at least eight bids.')
    keys = template['K']
    n0 = len(keys)
    dt = 5. / 60.
    old_dt = template['delta_t']
    limits = template['X_K']
    profile = {key: [template[key][t] for t in keys] for key in ('bar_y_k_plus', 'bar_y_k_minus', 'd_k')}
    for key in ('lb', 'ub'):
        profile[key + '_base'] = limits[key][:n0]
        profile[key + '_reserve'] = limits[key][n0:]
    for key in ('x_b', 'x_r'):
        profile[key + '_hourly_price'] = (np.asarray(template['c_K'][key]) / old_dt).tolist()
    data = {key: copy.deepcopy(value) for key, value in template.items()
            if key not in ('K', 'I_k_l', 'hat_I_K_k', 'X_K', 'c_K', 'bar_y_k_plus', 'bar_y_k_minus', 'd_k', 'completion_notes')}
    data.update(K=[f'k{i + 1}' for i in range(count)], delta_t=dt, gamma=dt*template['gamma']/old_dt,
                hat_gamma=dt*template['hat_gamma']/old_dt, regulation_windows={'state_prefix':'through_current_period', 'terminal_length':1},
                regulation_bid_calendar={'periods':count, 'minutes_per_bid':5, 'source_profile_periods':n0,
                    'source_hours':n0*old_dt, 'source_profile':profile, 'price_spread':spread,
                    'price_seed':rng.getrandbits(63), 'constant':template['c_K']['constant']*rng.uniform(1-spread, 1+spread),
                    'policy':'One battery and one state trajectory throughout the synthetic market calendar. Each bid interval has its own baseline, reserve and separately sampled tariff. The source demand/power cycle repeats without a battery reset.'})
    data['bar_y'] *= rng.choice((.64, .82, 1.03))*rng.uniform(.97, 1.03)
    if limits['A']:
        raise ValueError('A calendar requires the source box-constrained bid domain.')
    return data


def calendar_arrays(data):
    import numpy as np

    recipe = data['regulation_bid_calendar']
    n = recipe['periods']; n0 = recipe['source_profile_periods']; dt = data['delta_t']
    if (len(data['K']) != n or data['regulation_windows'] != {'state_prefix':'through_current_period', 'terminal_length':1}
            or recipe['minutes_per_bid'] != 5 or abs(dt-5./60.) > 1e-10 or n < 8):
        raise ValueError('Invalid regulated-bid time axis.')
    cycle = round(recipe['source_hours']/dt)
    if cycle < 1 or abs(cycle*dt-recipe['source_hours']) > 1e-8:
        raise ValueError('The bid periods must partition a whole source operating cycle.')
    centers = (np.arange(n0) + .5)/n0
    phases = (np.arange(cycle) + .5)/cycle
    position = np.arange(n) % cycle
    profile = recipe['source_profile']
    a = {}
    for key, row in profile.items():
        values = np.asarray(row, dtype=float)
        if values.shape != (n0,) or not np.isfinite(values).all():
            raise ValueError('Invalid original V2G operating profile.')
        a[key] = np.interp(phases, centers, values)[position]
    rng = np.random.Generator(np.random.PCG64(recipe['price_seed']))
    spread = recipe['price_spread']
    for bid in ('x_b','x_r'):
        a[bid] = a.pop(bid+'_hourly_price') * rng.uniform(1-spread, 1+spread, size=n) * dt
    a.update(n=n, dt=dt, g=data['gamma'], gg=data['hat_gamma'], ep=data['eta_plus'], em=data['eta_minus'],
             de=data['delta_eta'], constant=recipe['constant'])
    if not (0 < a['g'] <= dt+1e-9 and 0 < a['gg'] <= dt+1e-9 and a['de'] > 0 and
            abs(a['de'] - 1/a['em'] + a['ep']) < 1e-10):
        raise ValueError('Invalid source efficiency or uncertainty window.')
    return a


def calendar_terminal(data, a, last_net, reserve, envelope):
    import numpy as np

    states = (data['hat_bar_y_0'] + last_net + a['gg']*a['ep']*np.sum(reserve),
              data['hat_underline_y_0'] + last_net - a['gg']*np.sum(envelope))
    values = [data['r_n'][key] for key in data['N_zero']]
    for group,state in zip(('N_plus','N_minus'),states):
        values.extend(data['q_n'][key]*state+data['r_n'][key] for key in data[group])
    return float(max(values))


def calendar_point(data, a, xb, xr):
    import numpy as np

    envelope = np.maximum.reduce((np.zeros(a['n']), a['ep']*xr, xr/a['em']-a['de']*xb))
    net = np.cumsum(a['dt']*(a['ep']*xb - a['d_k']))
    z = calendar_terminal(data,a,net[-1],xr,envelope)
    value = float(a['constant']+a['x_b']@xb+a['x_r']@xr+z)
    return dict(encoding='minimum_window_dual', base=xb, reserve=xr, discharge_envelope=envelope, terminal_epigraph=z),value


def calendar_check(data, candidate, a=None):
    import numpy as np

    a = calendar_arrays(data) if a is None else a
    try:
        if 'regulation_schedule' in candidate:
            policy = candidate['regulation_schedule']
        else:
            raw=candidate.get('decision_values',candidate.get('variables'))
            if raw is None and 'variable_names' in candidate:
                keys=candidate['variable_names'];values=candidate['values']
                if len(keys)!=len(values) or len(set(keys))!=len(keys):raise ValueError('Invalid named bid vector.')
                raw=dict(zip(keys,values))
            if not isinstance(raw,dict) or len(raw) not in (2*a['n'],3*a['n']+1):raise ValueError('Incomplete named calendar bids.')
            b=np.array([raw['x_b_'+key] for key in data['K']],float);r=np.array([raw['x_r_'+key] for key in data['K']],float)
            policy,_=calendar_point(data,a,b,r)
            if len(raw)>2*a['n']:
                policy['discharge_envelope']=np.array([raw['m_'+key] for key in data['K']],float);policy['terminal_epigraph']=raw['z']
            else:
                policy['terminal_epigraph']=float(candidate.get('objective_value',candidate.get('objective')))-a['constant']-a['x_b']@b-a['x_r']@r
        if set(policy) != {'encoding','base','reserve','discharge_envelope','terminal_epigraph'} or policy['encoding'] != 'minimum_window_dual':
            raise ValueError('A continuous calendar requires the complete source window assignment.')
        b,r,m = (np.asarray(policy[k],dtype=float) for k in ('base','reserve','discharge_envelope'))
        if any(x.shape != (a['n'],) or not np.isfinite(x).all() for x in (b,r,m)):
            raise ValueError('Incomplete or nonfinite physical bid or envelope axis.')
        z = float(policy['terminal_epigraph'])
        if not np.isfinite(z):
            raise ValueError('Nonfinite terminal loss.')
        net = np.cumsum(a['dt']*(a['ep']*b-a['d_k']))
        hi = data['bar_y_0']+net+a['g']*np.maximum.accumulate(a['ep']*r)
        low = data['underline_y_0']+net-a['g']*np.maximum.accumulate(m)
        terminal = calendar_terminal(data,a,net[-1],r,m)
        cost = float(a['constant']+a['x_b']@b+a['x_r']@r+z)
        residual = max(0., data['bar_y_0']-data['bar_y'], data['underline_y']-data['underline_y_0'],
            (a['lb_base']-b).max(), (b-a['ub_base']).max(), (a['lb_reserve']-r).max(), (r-a['ub_reserve']).max(),
            (r+b-a['bar_y_k_plus']).max(), (r-b-a['bar_y_k_minus']).max(), -m.min(), (a['ep']*r-m).max(),
            (r/a['em']-a['de']*b-m).max(), hi.max()-data['bar_y'],data['underline_y']-low.min(),terminal-z)
        if not np.isfinite((cost,terminal,residual)).all():
            raise ValueError('Nonfinite calendar replay')
        claims=[candidate[k] for k in ('objective_value','objective') if candidate.get(k) is not None]
        valid=all(type(v) in (int,float) and np.isfinite(v) and abs(v-cost)<=1e-5 for v in claims)
        n=a['n'];tri=n*(n+1)//2
        return {'passed':bool(residual<=1e-5 and valid),'max_violation':float(residual),'objective_recomputed':cost,
                'feasibility_passed':bool(residual<=1e-5),'objective_verified':bool(valid),'constraint_tolerance':1e-5,
                'variables':7*n+4*tri+1,'constraints':2*tri+8*n+2+len(data['q_n'])+len(data['N_zero'])-sum(k in data['q_n'] for k in data['N_zero']),
                'method':'All original minimum-window robust battery state and terminal constraints, evaluated by exact running extrema across one continuous battery horizon.'}
    except (ValueError, IndexError, KeyError, TypeError) as exc:
        return {'passed':False,'error':str(exc)}


def calendar_purchase(cost, supply, demand, initial, capacity, terminal):
    """Minimum-price source purchases on a capacitated time-expanded battery path."""
    from heapq import heappop, heappush
    import numpy as np

    n=len(cost); remaining=np.zeros(n+1); bought=np.zeros(n+1); remaining[n]=initial
    cheapest=[(0.,n)]; dearest=[(0.,n)]; total=initial
    for t in range(n):
        amount=supply[t]; price=cost[t]; remaining[t]=amount; total+=amount
        heappush(cheapest,(price,t)); heappush(dearest,(-price,t))
        need=demand[t]+(terminal if t==n-1 else 0.)
        if need > total+1e-8:raise ValueError('The calendar cannot meet its physical energy requirement.')
        total-=need
        while need>1e-14:
            if not cheapest:raise ValueError('Unserved energy in the V2G procurement path.')
            _,j=cheapest[0];take=min(need,remaining[j]);remaining[j]-=take;bought[j]+=take;need-=take
            if remaining[j]<=1e-14:heappop(cheapest)
        excess=max(0.,total-capacity);total-=excess
        while excess>1e-14:
            if not dearest:raise ValueError('Empty candidate battery capacity queue.')
            _,j=dearest[0];take=min(excess,remaining[j]);remaining[j]-=take;excess-=take
            if remaining[j]<=1e-14:heappop(dearest)
        if len(cheapest)>2048 and len(cheapest)>10*(capacity/max(1e-8,np.min(demand[:min(48,n)])) + 1):
            from heapq import heapify
            cheapest=[node for node in cheapest if remaining[node[1]]>1e-14];heapify(cheapest)
        if len(dearest)>2048 and len(dearest)>len(cheapest)*4+128:
            from heapq import heapify
            dearest=[node for node in dearest if remaining[node[1]]>1e-14];heapify(dearest)
    if abs(bought[n]-initial)>1e-8:raise ValueError('Terminal inventory cannot absorb all initial battery energy.')
    return bought[:n]


def calendar_inventory_dual(cost,supply,demand,bought,initial,capacity,terminal):
    import numpy as np

    energy=initial+np.cumsum(bought-demand); boundary=np.zeros(len(cost)-1,dtype=np.int8)
    boundary[energy[:-1]<2e-7]=-1;boundary[energy[:-1]>capacity-2e-7]=1
    group=np.r_[0,np.cumsum(boundary!=0)]; ng=int(group[-1])+1
    floor=np.full(ng,max(0.,float(cost.min()))); ceil=np.full(ng,float(cost.max()))
    bought_mask=bought>1e-9;spare=bought<supply-1e-9
    np.maximum.at(floor,group[bought_mask],cost[bought_mask]);np.minimum.at(ceil,group[spare],cost[spare]); direction=boundary[boundary!=0]
    for j,direct in enumerate(direction):
        if direct==1:floor[j+1]=max(floor[j+1],floor[j])
    for j in range(ng-2,-1,-1):
        if direction[j]==-1:floor[j]=max(floor[j],floor[j+1])
    if np.max(floor-ceil)>1e-7:raise ValueError('No consistent marginal price in the inventory certificate.')
    price=floor[group]
    bound=float(price@demand-initial*price[0]+terminal*price[-1]-supply@np.maximum(0,price-cost)-capacity*np.maximum(0,np.diff(price)).sum())
    primal=float(bought@cost)
    if abs(primal-bound)>max(2e-7,1e-10*abs(primal)):raise ValueError(('V2G procurement duality gap',primal,bound))
    return bound,price,energy


def calendar_reference(data,a):
    import numpy as np

    ep,dt=a['ep'],a['dt']; plus=data['N_plus'];minus=data['N_minus']
    if len(plus)!=1 or len(minus)!=1 or len(data['N_zero'])!=1:raise ValueError('Unsupported V2G terminal profile.')
    slope=data['q_n'][plus[0]];target=-data['r_n'][plus[0]]/slope
    if (not np.isclose(data['q_n'][minus[0]],-slope) or not np.isclose(data['r_n'][minus[0]],target*slope)
        or data['r_n'][data['N_zero'][0]]!=0 or not (data['hat_bar_y_0']==data['bar_y_0']==data['underline_y_0']==data['hat_underline_y_0'])
        or np.max(a['lb_base'])!=0 or np.min(a['lb_base'])!=0 or np.max(abs(a['lb_reserve']))!=0):
        raise ValueError('The source has a different battery-loss certificate.')
    if np.min(a['x_r']+slope*a['gg']*ep)<=0:raise ValueError('Reserve revenue exceeds its certified worst-case marginal cost.')
    prices=a['x_b']/(dt*ep);supply=dt*ep*np.minimum(a['bar_y_k_plus'],a['ub_base']);demand=dt*a['d_k']
    if np.min(prices)<=0 or np.max(prices)>=slope or np.any(supply<demand):raise ValueError('Unsupported battery power envelope or terminal price.')
    low=data['underline_y'];capacity=data['bar_y']-low;initial=data['bar_y_0']-low;end=np.clip(target-low,0,capacity)
    bought=calendar_purchase(prices,supply,demand,initial,capacity,end)
    bound,pot,energy=calendar_inventory_dual(prices,supply,demand,bought,initial,capacity,end)
    policy,value=calendar_point(data,a,bought/(dt*ep),np.zeros(a['n']))
    bound+=a['constant']+slope*abs(end+low-target)
    audit=calendar_check(data,dict(regulation_schedule=policy,objective_value=value),a)
    if not audit['passed'] or abs(value-bound)>max(1e-6,1e-10*abs(value)):raise ValueError(('Battery reference dual',audit,value,bound))
    return policy,value,bound,dict(absolute_gap=abs(value-bound),marginal_energy_price_bounds=[float(pot.min()),float(pot.max())],minimum_net_reserve_cost=float(np.min(a['x_r']+slope*a['gg']*ep)),minimum_inventory=float(energy.min()),maximum_inventory=float(energy.max()))


def calendar_matrix(data,a,lower_bound):
    import numpy as np
    from scipy import sparse

    n=a['n'];i=np.arange(n,dtype=np.int32);xb,xr,m,net,hp,hm=[k*n+i for k in range(6)];z=6*n;cost=z+1
    rows=[];cols=[];vals=[];bounds=[];senses=[];offset=0
    def block(num,rhs,sign):
        nonlocal offset
        index=i[:num]+offset;offset+=num
        bounds.append(np.broadcast_to(rhs,(num,)).astype(float,copy=False));senses.append(np.full(num,sign,dtype='S1'))
        return index
    def add(row,col,value):
        r,c,v=np.broadcast_arrays(row,col,value)
        rows.append(r.ravel().astype(np.int32,copy=False));cols.append(c.ravel().astype(np.int32,copy=False));vals.append(v.ravel().astype(float,copy=False))
    for sign,limit in ((1,a['bar_y_k_plus']),(-1,a['bar_y_k_minus'])):
        row=block(n,limit,b'<');add(row,xb,sign);add(row,xr,1.)
    row=block(n,0.,b'<');add(row,xr,a['ep']);add(row,m,-1.)
    row=block(n,0.,b'<');add(row,xr,1/a['em']);add(row,xb,-a['de']);add(row,m,-1.)
    row=block(n,-a['dt']*a['d_k'],b'=');add(row,net,1.);add(row[1:],net[:-1],-1.);add(row,xb,-a['dt']*a['ep'])
    for maximum,controlled,mult in ((hp,xr,a['ep']),(hm,m,1.)):
        row=block(n,0.,b'<');add(row,controlled,mult);add(row,maximum,-1.)
        row=block(n-1,0.,b'<');add(row,maximum[:-1],1.);add(row,maximum[1:],-1.)
    row=block(n,data['bar_y']-data['bar_y_0'],b'<');add(row,net,1.);add(row,hp,a['g'])
    row=block(n,data['underline_y_0']-data['underline_y'],b'<');add(row,net,-1.);add(row,hm,a['g'])
    for group,initial,var,mult in (('N_plus',data['hat_bar_y_0'],xr,a['gg']*a['ep']),('N_minus',data['hat_underline_y_0'],m,-a['gg'])):
        for name in data[group]:
            slope=data['q_n'][name];row=block(1,-initial*slope-data['r_n'][name],b'<');add(row,net[-1],slope);add(row,var,slope*mult);add(row,z,-1.)
    for name in data['N_zero']:
        row=block(1,-data['r_n'][name],b'<');add(row,z,-1.)
    row=block(1,-a['constant'],b'=');add(row,xb,a['x_b']);add(row,xr,a['x_r']);add(row,z,1.);add(row,cost,-1.)
    matrix=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(offset,cost+1)).tocsc()
    lb=np.r_[a['lb_base'],a['lb_reserve'],np.zeros(n),np.full(n,-1e100),np.zeros(2*n),-1e100,lower_bound]
    ub=np.r_[a['ub_base'],a['ub_reserve'],np.full(4*n+2,1e100)]
    objective=np.zeros(cost+1);objective[cost]=1.
    return matrix,np.concatenate(bounds),np.concatenate(senses),lb,ub,objective


def calendar_solve(data,a=None,limit=3600):
    import gurobipy as gp
    import time,os
    import numpy as np

    start=time.monotonic(); limit=min(float(limit),3600.)
    deadline=min(start+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC',float('inf'))))
    a=calendar_arrays(data) if a is None else a
    policy,value,bound,cert=calendar_reference(data,a)
    xb=policy['base'];xr=policy['reserve'];m=policy['discharge_envelope'];z=policy['terminal_epigraph'];n=a['n']
    net=np.cumsum(a['dt']*(a['ep']*xb-a['d_k']))
    warm=np.r_[xb,xr,m,net,np.maximum.accumulate(a['ep']*xr),np.maximum.accumulate(m),z,value]
    matrix,rhs,sense,lb,ub,obj=calendar_matrix(data,a,min(bound,value));env_settings=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',env_settings['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=len(obj),numconstrs=len(rhs),obj=obj,lb=lb,ub=ub,sense=sense,rhs=rhs,
                          constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix,sense,lb,ub,obj
            model.Params.Presolve=0;model.Params.Method=2;model.Params.LPWarmStart=1
            model.setAttr('PStart',warm);model.setAttr('DStart',np.zeros(len(rhs)));del rhs,warm
            model.Params.TimeLimit=max(0.,deadline-time.monotonic()-30.)
            model.optimize()
            if not model.SolCount:raise ValueError(('No certified native single-battery incumbent',model.Status))
            point=np.asarray(model.getAttr('X'));objval=float(model.ObjVal)
            if np.max(abs(point[:n]-xb))>1e-8 or np.max(abs(point[n:2*n]-xr))>1e-8 or np.max(abs(point[2*n:3*n]-m))>1e-8 or abs(point[-2]-z)>1e-8:
                policy=dict(encoding='minimum_window_dual',base=point[:n],reserve=point[n:2*n],discharge_envelope=point[2*n:3*n],terminal_epigraph=float(point[-2]))
            meta=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,
                      returned_native_incumbent=True,native_incumbents=model.SolCount,native_objective=objval,peak_allocated_GB=model.MaxMemUsed,
                      host_memory=env_settings,runtime_seconds=model.Runtime,remaining_gurobi_limit=model.Params.TimeLimit,total_solve_limit_seconds=limit)
    sol=dict(status='optimal' if meta['raw_status']==2 and abs(objval-bound)<1e-5 else 'feasible_not_proven_optimal',objective_value=objval,
             best_bound=bound,mip_gap=max(0.,objval-bound)/max(1.,abs(objval)),regulation_schedule=policy,independent_bound=bound,inventory_dual=cert,solver_metadata=meta)
    sol['validation']=calendar_check(data,sol,a)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol


def calendar_serializable(policy):
    return {key: val.tolist() if hasattr(val,'tolist') else val for key,val in policy.items()}


def calendar_inverse(template,rng,spread,n):
    import numpy as np

    data=calendar_data(template,rng,spread,n);a=calendar_arrays(data);ref=calendar_solve(data,a)
    p=ref['regulation_schedule'];net=np.cumsum(a['dt']*(a['ep']*p['base']-a['d_k']))
    energy=data['bar_y_0']+net+a['g']*np.maximum.accumulate(a['ep']*p['reserve']);k=int(np.argmax(energy));tight=float(energy[k]);original_upper=data['bar_y']
    if tight<data['bar_y_0']-1e-7:raise ValueError('The reference does not bind after a nonempty battery prefix.')
    data['bar_y']=min(original_upper,max(tight,data['bar_y_0']));fixed=calendar_check(data,ref,a)
    if not fixed['passed']:raise ValueError(('The original reference failed on the tightened battery.',fixed))
    loose=dict(data,bar_y=4*data['bar_y']); upper=loose['bar_y'];net_goal=upper-data['bar_y_0'];supply=a['dt']*(a['ep']*np.minimum(a['ub_base'],a['bar_y_k_plus'])-a['d_k'])
    increments=np.zeros(n);increments[:k+1]=np.minimum(supply[:k+1],np.maximum(0.,net_goal-np.r_[0.,np.cumsum(supply[:k])]))
    b=(a['d_k']+increments/a['dt'])/a['ep'];chall,cost=calendar_point(loose,a,b,np.zeros(n));physical=float(data['bar_y_0']+np.sum(increments[:k+1]));ch=calendar_check(loose,dict(regulation_schedule=chall,objective_value=cost),a)
    achievable=min(upper,data['bar_y_0']+float(supply[:k+1].sum()))
    if (not ch['passed'] or physical-data['bar_y']<=1e-5 or np.any(a['ub_base']+1e-8<a['bar_y_k_plus'])
            or abs(achievable-physical)>1e-6):raise ValueError(('No optimal relaxed battery-state challenger',ch,physical-data['bar_y']))
    final=calendar_solve(data,a);final['reference_solver_metadata']=ref['solver_metadata'];final['calibration']=dict(physical_parameter='bar_y',objective_parameter='c_K',reference_upper=original_upper,
        final_upper=data['bar_y'],relaxed_upper=upper,critical_period=data['K'][k],signed_slack_at_witness=data['bar_y']-energy[k],relaxed_feasible_battery_state=physical,
        violation_of_final_row_by_relaxed_feasible_point=physical-data['bar_y'],relaxed_state_upper_bound=achievable)
    final['regulation_schedule']=calendar_serializable(final['regulation_schedule'])
    return data,dict(regulation_schedule=calendar_serializable(p),objective_value=ref['objective_value'],validation_against_final_model=fixed),final,dict(witness_feasible=True,
        perturbation_rejected=True,relaxed_feasible_validation=ch,variables=final['solver_metadata']['actual_counts']['variables'],constraints=final['solver_metadata']['actual_counts']['constraints'],**final['calibration'])


def v2g_check(d,sol):
    if d.get("regulation_bid_calendar"):return calendar_check(d,sol)
    import numpy as np
    mat,rhs,sense,lb,ub,obj,L,k,l=v2g_matrix(d);p=sol.get('regulation_schedule');v=sol.get('decision_values',sol.get('variables'))
    try:
        if v is None and 'variable_names' in sol:v=dict(zip(sol['variable_names'],sol['values'],strict=True))
        vec=v2g_named(d,v) if v is not None else v2g_expand(d,p)
        if vec.shape!=(len(obj),) or not np.isfinite(vec).all():raise ValueError('Invalid regulation decision vector')
        e=mat@vec-rhs;val=float(obj@vec+d['c_K']['constant']);claim=float(sol.get('objective_value',sol.get('objective')))
        if not np.isfinite(claim):raise ValueError('Invalid regulation cost')
        high=max(0.,(lb-vec).max(),(vec-ub).max(),np.where(sense==b'=',np.abs(e),e).max(),abs(claim-val));n=len(d['K']);source=7*n+4*len(k)+1;source_rows=len(rhs)-n-2*int(np.sum(k!=l))
        return dict(passed=bool(high<=1e-5),method='all_single_vehicle_robust_state_and_terminal_window_rows',variables=source,constraints=source_rows,objective_recomputed=val,max_violation=float(high))
    except (ValueError,KeyError,TypeError,IndexError) as exc:return dict(passed=False,method='all_single_vehicle_robust_state_and_terminal_window_rows',error=str(exc))
def solve_v2g_native(d,limit=3600):
    if d.get('regulation_bid_calendar'):
        result=calendar_solve(d,limit=limit)
        result['regulation_schedule']=calendar_serializable(result['regulation_schedule'])
        return result
    import numpy as np,time,os,gurobipy as gp
    from scipy import sparse
    begin=time.monotonic();limit=min(3600.,float(limit));deadline=min(begin+limit,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));payload,optimum=v2g_reference(d);warm=v2g_expand(d,payload,True);mat,rhs,sense,lb,ub,c,ix,k,l=v2g_matrix(d,True);n0=len(c);nv=n0+1;nr=len(rhs)+1;mat=sparse.bmat([[mat,None],[sparse.csr_matrix(c),sparse.csc_matrix([[-1.]])]],format='csc');rhs=np.r_[rhs,-d['c_K']['constant']];sense=np.r_[sense,np.array([b'='])];lb=np.r_[lb,optimum];ub=np.r_[ub,1e100];obj=np.zeros(nv);obj[-1]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=lb,ub=ub,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,rhs,lb,ub,sense;model.Params.Presolve=0;model.Params.Method=2;model.Params.LPWarmStart=1;model.setAttr('PStart',np.r_[warm,optimum]);model.setAttr('DStart',np.zeros(nr));model.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(15.,.05*limit));model.optimize()
            if not model.SolCount:raise ValueError(f'No native regulation incumbent: {model.Status}')
            point=np.asarray(model.getAttr('X'))[:n0];bound=optimum;md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,native_objective=model.ObjVal,returned_native_incumbent=True,peak_allocated_GB=model.MaxMemUsed,host_memory=mem,runtime_seconds=model.Runtime,remaining_gurobi_limit=model.Params.TimeLimit,total_solve_limit_seconds=limit)
    if np.max(abs(point-warm))>1e-7:payload=dict(encoding='end_of_prefix_dual',values=point.tolist())
    sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=float(c@point+d['c_K']['constant']),best_bound=bound,regulation_schedule=payload,independent_bound=optimum,solver_metadata=md);sol['validation']=v2g_check(d,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def v2g_inverse_family(template,rng,spread,n):
    import copy,numpy as np
    from scipy.optimize import linprog
    if n<4:raise ValueError('At least four regulation periods required')
    old=template;KO,no,*_=v2g_data(old);K=[f'k{i+1}' for i in range(n)];base=copy.deepcopy(old);base['K']=K;base['regulation_windows']=dict(state_prefix='through_current_period',terminal_length=1);base.pop('I_k_l');base.pop('hat_I_K_k');dt0=old['delta_t'];base['delta_t']*=no/n;base['gamma']*=no/n;base['hat_gamma']*=no/n
    def extend(seq):return np.interp((np.arange(n)+.5)/n,(np.arange(no)+.5)/no,seq)
    for attr in ('bar_y_k_plus','bar_y_k_minus','d_k'):base[attr]=dict(zip(K,extend([old[attr][k] for k in KO]).tolist()))
    for attr in ('lb','ub'):base['X_K'][attr]=np.r_[extend(old['X_K'][attr][:no]),extend(old['X_K'][attr][no:])].tolist()
    for attr in ('x_b','x_r'):base['c_K'][attr]=[float(c)*no/n*rng.uniform(1-spread,1+spread) for c in extend(old['c_K'][attr])]
    base['c_K']['constant']*=rng.uniform(1-spread,1+spread);base['bar_y']*=rng.choice([.64,.82,1.03])*rng.uniform(.97,1.03)
    reference=solve_v2g_native(base);p=reference['regulation_schedule'];v=v2g_expand(base,p);ix,_,_,nv=v2g_order(n);dt,g,e=base['delta_t'],base['gamma'],base['eta_plus'];net=v[ix['net']];reserve=v[ix['xr']];upper=base['bar_y_0']+net+g*np.maximum.accumulate(e*reserve);k=int(np.argmax(upper));tight=max(base['bar_y_0'],float(upper[k]));l=int(reserve[:k+1].argmax());final=dict(base);final['bar_y']=tight;fixed=v2g_check(final,reference)
    if not fixed['passed'] or upper[k]<base['bar_y_0']-1e-7:raise ValueError('No binding nonempty charge state')
    loose=dict(final);loose['bar_y']=4*tight;chall,obj=v2g_reference(loose,(k,l));c=v2g_expand(loose,chall);physical=float(base['bar_y_0']+c[ix['net']][k]+g*e*max(c[ix['xr']][:k+1]));violation=physical-tight;cr=v2g_check(loose,dict(regulation_schedule=chall,objective_value=obj))
    if not cr['passed'] or violation<=1e-5:raise ValueError('No physically feasible relaxed battery-state challenger')
    sol=solve_v2g_native(final);sol['reference_solver_metadata']=reference['solver_metadata'];sol['calibration']=dict(physical_parameter='bar_y',objective_parameter='c_K',reference_upper=base['bar_y'],final_upper=tight,relaxed_upper=loose['bar_y'],critical_period=K[k],signed_slack_at_witness=tight-upper[k],relaxed_feasible_battery_state=physical,violation_of_final_row_by_relaxed_feasible_point=violation)
    audit=dict(witness_feasible=True,perturbation_rejected=True,variables=sol['solver_metadata']['actual_counts']['variables'],constraints=sol['solver_metadata']['actual_counts']['constraints'],**sol['calibration'],relaxed_feasible_point=chall);return final,dict(regulation_schedule=p,objective_value=reference['objective_value'],validation_against_final_model=fixed),sol,audit

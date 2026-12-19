import itertools
import math
import numpy as np

MODEL = '00de11e16b86256db7595f5f9c4670c9999c853348c7f37eb9e013ba5c4ff177'
FLEETS = {'small_01':(2,1),'small_02':(2,2),'small_03':(2,2),'medium_01':(3,4),'medium_02':(4,3),'medium_03':(5,2),'medium_04':(6,1),'large_01':(7,2),'large_02':(7,3),'large_03':(7,4)}
TIERS = {'small':3,'medium':4,'large':3}
COSTS = ('operating_waiting','operating_alighting_delay','standby_deadhead','retired_operation','retired_alighting_delay')
SLOPES = ('early','late','availability')
WINDOW = 'Four hours from parameters.initial_state in USD, including the full retirement charges of final commitments.'
PAGES = (3,4,5,6,7,8,9,10,11,12,14,15)
BITS = 1074


def _need(ok,label):
    if not ok:
        raise ValueError(label)


def _number(x):
    # Every Python int is finite. In particular, never pass a JSON integer to isfinite.
    return type(x) is int or (type(x) is float and math.isfinite(x))


def _vector(x,n):
    return type(x) is list and len(x)==n and all(_number(v) for v in x)


def _same(x,y,label,atol=2e-12,rtol=4e-13):
    if type(y) is dict:
        _need(type(x) is dict and set(x)==set(y),label)
        for k in y:
            _same(x[k],y[k],label,atol,rtol)
    elif type(y) is list:
        _need(type(x) is list and len(x)==len(y),label)
        for a,b in zip(x,y):
            _same(a,b,label,atol,rtol)
    elif type(y) is float:
        _need(_number(x) and math.isfinite(y),label)
        # Range comparison works exactly for int versus float, including huge integers.
        radius = atol+rtol*abs(y)
        _need(y-radius<=x<=y+radius,label)
    else:
        _need(type(x) is type(y) and x==y,label)


def _config(seed):
    return {'seed':seed,'step_seconds':10,'epochs':24,'training_paths':50,'held_out_pairs':12,'forecasts':4,'spread':0.4,'perturb':0.02,'early_fraction':0.30,'late_fraction':0.20}


def _bounds(p):
    h = p['L']/2
    vmin = p['E']*(1-p['lambda']*p['B']*p['L'])
    q = vmin/h
    cap = max(p['derived']['O_eq'],p['lambda']*p['L']/(q*(2-q)))
    return {'speed_lower':vmin,'speed_upper':p['E'],'load_upper':cap,'deadhead_steps_upper':h/p['E'],'retirement_steps_upper':h/p['E']+p['A']*cap}


def _base(ident,seed):
    _need(type(ident) is str and ident in FLEETS and type(seed) is int,'registered ID and integer seed')
    tier,suffix = ident.split('_')
    n,m = FLEETS[ident]
    km,kmh,a,b,noise = (5,25,4,8,0.086) if tier=='small' else (9,30,2,4,0.045)
    raw = {'route_km':km,'cruise_kmh':kmh,'step_seconds':10,'demand_per_km_hour':27,'alighting_seconds':a,'boarding_seconds':b,'noise_km_per_minute':noise,'passenger_usd_per_hour':10,'agency_usd_per_hour':37}
    length,e,lam = 1000.*km,1000.*kmh/360,27./360000
    sigma = 1000*noise/6
    spacing = length/n
    v = e*(1-lam*(b/10)*spacing)
    frac = (2*v/length)*(2-2*v/length)
    eq = lam*spacing/frac
    start = [(n-1-j)*spacing for j in range(n)]
    park = [((20*i+7*int(suffix))%(20*m))*length/(20*m) for i in range(m)]
    law = {'family':'normal','mean':0.,'variance':sigma*sigma,'independent_across_buses':True,'independent_across_steps':True}
    derived = {'S':spacing,'V':v,'f':frac,'O_eq':eq,'schedule':{'initial':start,'increment':v},'disturbance_law':law,'deadheading':{'length':length}}
    initial = {'epsilon':[0.]*n,'O':[eq]*n,'tau_R':[0.]*m,'y_R':park}
    p = {'N':n,'M':m,'L':length,'Delta':60,'E':e,'lambda':lam,'A':a/10,'B':b/10,'sigma':sigma,'mu':10/360,'c_M':37/360,'derived':derived,'initial_state':initial,'experiment':_config(seed%(1<<64))}
    target = [x+60*v for x in start]
    witness = {'support_point':'zero operating innovations for one interval','pairs':[[0,0]],'pre_y':target,'pre_O':[eq]*n,'post_epsilon':[0.]*n,'post_O':[0.]+[eq]*(n-1),'post_tau_R':[length/(2*e)+a*eq/10]+[0.]*(m-1),'post_y_R':[target[0]]+[0.]*(m-1),'waiting_usd':60*n*p['mu']*lam*spacing**2/(2*v)}
    count = sum(math.comb(m,k)*math.perm(n,k) for k in range(min(n,m)+1))
    stage = {'assignments':n*m,'availability':m,'state_coordinates':2*(n+m),'rows_21_to_27':2*n+5*m,'all_available_matchings':count}
    construction = {'model_id':MODEL,'physical_base':raw,'units':'metres, ten-second steps, passengers, USD','source_pages':list(PAGES),'provenance':'Route and fleet references on physical pp. 9–12. Larger-route demand, noise conversion, parking, fit and paths are experimental. The witness is a zero-probability point in the support.','bounds':_bounds(p),'stage':stage,'witness':witness}
    return {'instance_id':ident,'size':tier,'scale':n+m,'parameters':p,'construction':construction}


def _inspect(inst,fitted=True):
    # Reconstruct from physical units and source equations at the paths consumed below.
    ident = inst['instance_id']
    _need(type(ident) is str and ident in FLEETS,'instance ID')
    tier,suffix = ident.split('_')
    j = int(suffix)
    if tier=='small':
        n,m = 2,1 if j==1 else 2
    elif tier=='medium':
        n,m = 2+j,5-j
    else:
        n,m = 7,j+1
    _same(inst['size'],tier,'tier')
    _same(inst['scale'],n+m,'fleet scale')
    p,c = inst['parameters'],inst['construction']
    for key,val in [('N',n),('M',m),('Delta',60)]:
        _same(p[key],val,key)
    _same(c['model_id'],MODEL,'frozen model')
    _same(c['source_pages'],list(PAGES),'physical pages')
    _same(c['units'],'metres, ten-second steps, passengers, USD','units')
    km,kmh,a,b,sig = (5,25,4,8,0.086) if n==2 else (9,30,2,4,0.045)
    raw = c['physical_base']
    _same(raw,{'route_km':km,'cruise_kmh':kmh,'step_seconds':10,'demand_per_km_hour':27,'alighting_seconds':a,'boarding_seconds':b,'noise_km_per_minute':sig,'passenger_usd_per_hour':10,'agency_usd_per_hour':37},'physical base',0,0)
    sec = raw['step_seconds']
    length,e = km*1000.,kmh*sec/3.6
    lam = raw['demand_per_km_hour']*sec/3600000
    for key,val in [('L',length),('E',e),('lambda',lam),('A',a/sec),('B',b/sec),('sigma',sig*1000*sec/60),('mu',10*sec/3600),('c_M',37*sec/3600)]:
        _same(p[key],float(val),key,0,3e-15)
        _need(p[key]>0,'positive experimental parameter')
    d = p['derived']
    h,s = length/2,length/n
    v = e-e*lam*(b/sec)*s
    # Trapezoid integral of the triangular conditional density on [0,V].
    f = v*(2/h+2*(h-v)/h**2)/2
    eq = lam*s/f
    for key,val in [('S',s),('V',v),('f',f),('O_eq',eq)]:
        _same(d[key],float(val),'derived '+key)
    _need(0<d['f']<1 and 0<d['V']<h,'alighting distribution domain')
    _same(1/d['V'],1/e+p['B']*lam*s/d['V'],'speed balance')
    _same(d['O_eq']*d['f'],lam*s,'equilibrium balance')
    start = [(n-1-i)*s for i in range(n)]
    _same(d['schedule'],{'initial':start,'increment':v},'schedule')
    _same(d['deadheading'],{'length':length},'loop evaluator',0,0)
    _same(d['disturbance_law'],{'family':'normal','mean':0.,'variance':p['sigma']**2,'independent_across_buses':True,'independent_across_steps':True},'product normal law',0,0)
    st = p['initial_state']
    park = [((i+.35*j)*length/m)%length for i in range(m)]
    _same(st,{'epsilon':[0.]*n,'O':[eq]*n,'tau_R':[0.]*m,'y_R':park},'four physical starting blocks')
    _need(all(x==0 for x in st['epsilon']+st['tau_R']),'exact initial readiness and service')
    cfg = p['experiment']
    _need(type(cfg['seed']) is int and 0<=cfg['seed']<1<<64,'seed')
    _same(cfg,{'seed':cfg['seed'],'step_seconds':10,'epochs':24,'training_paths':50,'held_out_pairs':12,'forecasts':4,'spread':0.4,'perturb':0.02,'early_fraction':0.30,'late_fraction':0.20},'experimental design',0,0)
    slow = e-e*lam*(b/sec)*length
    _need(0<slow<=v<=e<h and h/e<=p['Delta'],'uniform speed and insertion domains')
    cap = max(eq,lam*length/(1-(1-slow/h)**2))
    duration = h/e+p['A']*cap
    _need(duration<60,'retirement work bound')
    _same(c['bounds'],{'speed_lower':slow,'speed_upper':e,'load_upper':cap,'deadhead_steps_upper':h/e,'retirement_steps_upper':duration},'physical envelope')
    count = sum(math.comb(n,k)*math.comb(m,k)*math.factorial(k) for k in range(min(n,m)+1))
    _same(c['stage'],{'assignments':n*m,'availability':m,'state_coordinates':2*n+2*m,'rows_21_to_27':2*n+5*m,'all_available_matchings':count},'stage dimensions')
    target = [a0+p['Delta']*v for a0 in start]
    _same(c['witness'],{'support_point':'zero operating innovations for one interval','pairs':[[0,0]],'pre_y':target,'pre_O':[eq]*n,'post_epsilon':[0.]*n,'post_O':[0.]+[eq]*(n-1),'post_tau_R':[h/e+p['A']*eq]+[0.]*(m-1),'post_y_R':[target[0]]+[0.]*(m-1),'waiting_usd':60*p['mu']*lam*length*s/(2*v)},'analytical exchange witness')
    if fitted:
        fit = p['fitted_vfa']
        _need(type(fit) is dict and set(fit)=={'early','late','availability','visits','training_stages'},'fit fields')
        _same(fit['training_stages'],1200,'training stage count')
        visits = fit['visits']
        _need(type(visits) is list and len(visits)==3,'visit blocks')
        for k,dim,row in zip(SLOPES,(n,n,m),visits):
            _need(_vector(fit[k],dim) and all(abs(x)<=1e100 for x in fit[k]),'finite planning coefficients')
            _need(type(row) is list and len(row)==dim and all(type(x) is int and 0<=x<=1200 for x in row),'visits')
        _need(sum(visits[2])==1200 and all(a+b<=1200 for a,b in zip(visits[0],visits[1])),'visit budget')


def _roster(instances):
    _need(type(instances) is list and len(instances)==10,'ten actual instances')
    ids = [i['instance_id'] for i in instances]
    _need(set(ids)==set(FLEETS),'missing or duplicate ID')
    counts = {tier:sum(i['size']==tier for i in instances) for tier in TIERS}
    _same(counts,TIERS,'tier counts')
    signatures = set()
    for i in instances:
        _inspect(i,False)
        p = i['parameters']
        signatures.add((p['N'],p['M'],p['L'],tuple(p['initial_state']['y_R'])))
    _need(len(signatures)==10,'distinct mathematical data')
    return counts


def _unit(x):
    if isinstance(x,(int,np.integer)):
        return int(x)<<BITS
    top,den = float(x).as_integer_ratio()
    return top<<(BITS+1-den.bit_length())


def _units(a):
    arr = np.asarray(a,dtype=object)
    return np.asarray([_unit(v) for v in arr.flat],dtype=object).reshape(arr.shape)


def _metres(a):
    return np.asarray(np.asarray(a,dtype=object)/(1<<BITS),dtype=float)


def _geom(p):
    sch = p['derived']['schedule']
    return _unit(p['L']),_units(sch['initial']),_unit(sch['increment']),_unit(p['derived']['deadheading']['length'])


def _target(g,t):
    return g[1]+g[2]*t


def _gap(y,period):
    return _metres((np.roll(y,1,axis=-1)-y)%period)


def _arc(a,b,period):
    r = (a-b)%period
    return _metres(np.minimum(r,period-r))


def _ordered(y,o,period):
    n = y.shape[-1]
    rows = y.reshape(-1,n)
    changed = np.flatnonzero(np.any(rows[:,:-1]<rows[:,1:],axis=1)|(rows[:,0]-rows[:,-1]>period))
    if not len(changed):
        return y,o
    part = rows[changed]
    order = np.argsort(-part,axis=1,kind='stable')
    moved = np.take_along_axis(part,order,axis=1)
    far = np.flatnonzero(moved[:,0]-moved[:,-1]>period)
    if len(far):
        source = part[far]
        r = source%period
        winding = (source//period).sum(axis=1)
        q,h = winding//n,np.asarray(winding%n,dtype=int)
        ranks = np.argsort(-r,axis=1,kind='stable')
        slot = np.arange(n)[None,:]
        perm = np.take_along_axis(ranks,(slot-h[:,None])%n,axis=1)
        order[far] = perm
        moved[far] = (q[:,None]+(slot<h[:,None]))*period+np.take_along_axis(r,perm,axis=1)
    out = rows.copy()
    out[changed] = moved
    if o is None:
        return out.reshape(y.shape),None
    loads = o.reshape(-1,n).copy()
    loads[changed] = np.take_along_axis(loads[changed],order,axis=1)
    return out.reshape(y.shape),loads.reshape(o.shape)


def _uniform(p,stream,ep,count):
    origin = (p['experiment']['seed']+(stream<<56)+(ep<<28))%(1<<64)
    x = np.arange(count,dtype=np.uint64)+np.uint64(origin)
    x = (x+np.uint64(1))*np.uint64(11400714819323198485)
    x = (x^(x>>np.uint64(30)))*np.uint64(13787848793156543929)
    x = (x^(x>>np.uint64(27)))*np.uint64(10723151780598845931)
    x = x^(x>>np.uint64(31))
    return ((x>>np.uint64(12)).astype(float)+0.5)*2.0**-52


def _noise(p,stream,ep,runs):
    shape = (p['Delta'],runs,p['N'])
    count = math.prod(shape)
    u = _uniform(p,stream,ep,2*count)
    z = np.sqrt(-2*np.log(u[:count]))*np.cos(math.tau*u[count:])
    law = p['derived']['disturbance_law']
    return _units(law['mean']+math.sqrt(law['variance'])*z).reshape(shape)


def _roll(p,g,t,y,o,noise):
    h,v = p['L']/2,p['derived']['V']
    wait,delay = np.zeros(len(y)),np.zeros(len(y))
    for k,shock in enumerate(noise):
        gap = _gap(y,g[0])
        speed = p['E']*(1-p['lambda']*p['B']*gap)
        q = speed/h
        frac = q*(2-q)
        wait += .5*p['mu']*p['lambda']*np.sum(gap*gap/speed,axis=1)
        late = np.maximum(_metres(_target(g,t+k)-y)/v,0.)
        delay += p['mu']*np.sum(late*o*frac,axis=1)
        load = np.maximum(o*(1-frac),0.)+p['lambda']*gap
        y,o = _ordered(y+_units(speed)+shock,load,g[0])
    return y,o,wait,delay


def _retire(p,eps,load):
    h,e,v = p['L']/2,p['E'],p['derived']['V']
    tau = h/e+p['A']*load
    steps = math.ceil(float(np.max(tau))) if tau.size else 0
    _need(steps<=60,'retirement exceeds verified physical envelope')
    left = np.full(load.shape,h)
    density = load/h**2
    cost = np.zeros(load.shape)
    for j in range(steps):
        weight = np.clip(tau-j,0.,1.)
        # O=K*d^2 on an initialized retirement. Stop and discharge at the endpoint.
        speed = 1/(1/e+np.maximum(p['A']*density*(2*left-1),0.))
        moved = np.where((weight>0)&(load>0)&(left>0),np.minimum(speed,left),0.)
        off = density*moved*(2*left-moved)
        late = np.maximum((eps+j*v-(h-left))/v,0.)
        cost += p['mu']*weight*late*off
        left -= moved
    return tau,p['c_M']*tau,cost


def _menu(n,m):
    rows,masks = [],[]
    for row in itertools.product(range(-1,n),repeat=m):
        cols = [j for j in row if j>=0]
        if len(cols)==len(set(cols)):
            rows.append(row)
            masks.append(sum(1<<j for j in cols))
    distinct = sorted(set(masks))
    index = {mask:k for k,mask in enumerate(distinct)}
    bits = np.asarray([[bool(mask&(1<<j)) for j in range(n)] for mask in distinct])
    return np.asarray(rows,dtype=int),np.asarray([index[k] for k in masks]),bits,distinct


def _dp(p,masks,group,dist,tau):
    table = {0:0.}
    for i,r in enumerate(tau):
        if r!=0:
            continue
        new = dict(table)
        for prev,cost in table.items():
            for j,arc in enumerate(dist[i]):
                bit = 1<<j
                if prev&bit or arc>p['Delta']*p['E']:
                    continue
                k = prev|bit
                val = cost+p['c_M']*arc/p['E']
                if k not in new or val<new[k]:
                    new[k] = val
        table = new
    return min(group[i]+table[m] for i,m in enumerate(masks) if m in table)


def _plan(p,g,menu,slopes,t,y,o,tau,pos,bank,check=False):
    rows,groups,bits,masks = menu
    n,k = p['N'],bank.shape[1]
    desired = _target(g,t+p['Delta'])
    supply = np.concatenate(([0.],np.cumsum(slopes[2])))
    choices,values = [],[]
    for first in range(0,len(y),16):
        sl = slice(first,first+16)
        b = len(y[sl])
        fy,fo,w,d = _roll(p,g,t,np.repeat(y[sl],k,axis=0),np.repeat(o[sl],k,axis=0),np.tile(bank,(1,b,1)))
        fy,fo = fy.reshape(b,k,n),fo.reshape(b,k,n)
        _,agency,pax = _retire(p,_metres(desired-fy),fo)
        after = np.where(bits[None,None,:,:],desired,fy[:,:,None,:])
        after,_ = _ordered(after,None,g[0])
        dev = _metres(desired-after)
        group = np.mean(np.where(dev<0,slopes[0]*dev,slopes[1]*dev).sum(axis=-1),axis=1)
        group += np.mean(agency+pax,axis=1)@bits.T
        next_count = (tau[sl]<=p['Delta']).sum(axis=1)[:,None]-bits.sum(axis=1)[None,:]
        group += supply[np.maximum(next_count,0)]
        arcs = _arc(pos[sl,:,None],desired,g[3])
        scores = group[:,groups].copy()
        for i in range(p['M']):
            col = rows[:,i]
            used = col>=0
            arc = arcs[:,i,col]
            scores += np.where(used,arc*(p['c_M']/p['E']),0.)
            scores[used & ((tau[sl,i,None]!=0)|(arc>p['Delta']*p['E']))] = math.inf
        win = np.argmin(scores,axis=1)
        best = scores[np.arange(b),win]
        _need(np.all(np.isfinite(best)),'finite sampled minimum')
        if check:
            for r in range(b):
                _same(float(best[r]),float(_dp(p,masks,group[r],arcs[r],tau[first+r])),'independent matching minimum',2e-9,3e-12)
        choices.append(rows[win])
        values.append(best+(w+d).reshape(b,k).mean(axis=1))
    return np.concatenate(choices),np.concatenate(values)


def _pairs(row):
    return [[i,int(j)] for i,j in enumerate(row) if j>=0]


def _admissible(p,pairs,tau):
    _need(type(pairs) is list and len(pairs)<=min(p['N'],p['M']),'matching cardinality')
    used,services = set(),set()
    for pair in pairs:
        _need(type(pair) is list and len(pair)==2 and all(type(x) is int for x in pair),'integer pair')
        i,j = pair
        _need(0<=i<p['M'] and 0<=j<p['N'] and i not in used and j not in services and tau[i]==0,'assignment incidence and current readiness')
        used.add(i)
        services.add(j)


def _exchange(p,g,t,y,o,tau,pos,act):
    _need(act.shape==(len(y),p['M']) and np.issubdtype(act.dtype,np.integer) and np.all((act>=-1)&(act<p['N'])),'assignment encoding')
    target = _target(g,t+p['Delta'])
    rr,ii = np.nonzero(act>=0)
    jj = act[rr,ii]
    _need(len(set(zip(rr.tolist(),jj.tolist())))==len(rr) and np.all(tau[rr,ii]==0),'simultaneous matching and current availability')
    dist = _arc(pos[rr,ii],target[jj],g[3])
    _need(np.all(dist<=p['E']*p['Delta']),'insertion lead time')
    outgoing,loads = y[rr,jj],o[rr,jj]
    dur,agency,delay = _retire(p,_metres(target[jj]-outgoing),loads)
    nt = np.maximum(tau-p['Delta'],0.)
    nr = np.zeros(pos.shape,dtype=object)
    nt[rr,ii],nr[rr,ii] = dur,outgoing
    yy,oo = y.copy(),o.copy()
    yy[rr,jj],oo[rr,jj] = target[jj],0.
    yy,oo = _ordered(yy,oo,g[0])
    charges = np.zeros((len(y),3))
    for col,val in enumerate((dist*p['c_M']/p['E'],agency,delay)):
        np.add.at(charges[:,col],rr,val)
    return yy,oo,nt,nr,charges


def _fit(p,audit=False):
    cfg,d = p['experiment'],p['derived']
    n,m,h,runs = p['N'],p['M'],p['Delta'],cfg['training_paths']
    g,menu = _geom(p),_menu(n,m)
    dev = (2*_uniform(p,0,0,runs*n).reshape(runs,n)-1)*cfg['spread']*d['S']
    y = _target(g,0)-_units(dev)
    o,tau = np.full((runs,n),d['O_eq']),np.zeros((runs,m))
    pos = _units(p['L']*_uniform(p,0,1,runs*m).reshape(runs,m))
    ref = p['c_M']*(.75*p['L']/p['E']+p['A']*d['O_eq'])
    slopes = [np.full(n,-ref/(cfg['early_fraction']*d['S'])),np.full(n,ref/(cfg['late_fraction']*d['S'])),np.zeros(m)]
    mass = [np.ones_like(a) for a in slopes]
    for ep in range(cfg['epochs']):
        t = ep*h
        bank = _noise(p,2,ep,cfg['forecasts'])
        act,base = _plan(p,g,menu,slopes,t,y,o,tau,pos,bank,audit)
        sums = [np.zeros_like(a) for a in slopes]
        visits = [np.zeros_like(a) for a in slopes]
        eps = _target(g,t)-y
        for j in range(n):
            dx = np.where(eps[:,j]<0,-1.,1.)*cfg['perturb']*d['S']
            yy = y.copy()
            yy[:,j] -= _units(dx)
            legal = np.all(yy[:,:-1]>=yy[:,1:],axis=1)&(yy[:,0]-yy[:,-1]<=g[0])
            if np.any(legal):
                _,new = _plan(p,g,menu,slopes,t,yy[legal],o[legal],tau[legal],pos[legal],bank)
                grad = (new-base[legal])/dx[legal]
                for side,take in enumerate((dx[legal]<0,dx[legal]>0)):
                    sums[side][j] = np.sum(grad[take])
                    visits[side][j] = np.count_nonzero(take)
        count = (tau==0).sum(axis=1)
        up = count<m
        row = np.argmax(np.where(up[:,None],tau>0,tau==0),axis=1)
        tt = tau.copy()
        tt[np.arange(runs),row] = np.where(up,0.,p['L']/(4*p['E']))
        _,new = _plan(p,g,menu,slopes,t,y,o,tt,pos,bank)
        seg = np.where(up,count,count-1)
        np.add.at(sums[2],seg,(new-base)*np.where(up,1.,-1.))
        np.add.at(visits[2],seg,1.)
        for side in range(3):
            slopes[side] = (mass[side]*slopes[side]+sums[side])/(mass[side]+visits[side])
            mass[side] += visits[side]
        fy,fo,_,_ = _roll(p,g,t,y,o,_noise(p,1,ep,runs))
        y,o,tau,pos,_ = _exchange(p,g,t,fy,fo,tau,pos,act)
    fit = {k:x.tolist() for k,x in zip(SLOPES,slopes)}
    fit['visits'] = [(w-1).astype(int).tolist() for w in mass]
    fit['training_stages'] = runs*cfg['epochs']
    return fit


def make_instance(instance_id,seed):
    inst = _base(instance_id,seed)
    _inspect(inst,False)
    inst['parameters']['fitted_vfa'] = _fit(inst['parameters'])
    _inspect(inst)
    return inst


def _slopes(p):
    return [np.asarray(p['fitted_vfa'][k],dtype=float) for k in SLOPES]


def policy(instance,tick,state,integer_distance_units=False):
    # The public default uses metres. Exact mode accepts dyadic integer numerators.
    p = instance['parameters']
    n,m,h = p['N'],p['M'],p['Delta']
    _need(type(tick) is int and tick>=0 and tick%h==0 and type(integer_distance_units) is bool,'decision epoch and encoding')
    _need(type(state) is dict and set(state)=={'epsilon','O','tau_R','y_R'},'four observed blocks')
    for name,dim in [('epsilon',n),('O',n),('tau_R',m),('y_R',m)]:
        _need(_vector(state[name],dim),'finite JSON observations')
        if integer_distance_units and name in ('epsilon','y_R'):
            _need(all(type(x) is int for x in state[name]),'integer distance numerators')
    tau,o = state['tau_R'],state['O']
    _need(all(x>-1 for x in tau),'no feasible binary availability for this residual')
    answer = {'u':[int(x<=0) for x in tau],'pairs':[]}
    cap = _bounds(p)['load_upper']*(1+1e-13)
    limit = (10**120)<<BITS if integer_distance_units else 10**120
    if any(x<0 for x in tau) or any(x<0 or x>cap for x in o) or any(abs(x)>limit for x in state['epsilon']):
        return answer
    g = _geom(p)
    eps = np.asarray(state['epsilon'],dtype=object) if integer_distance_units else _units(state['epsilon'])
    y = _target(g,tick)-eps
    if np.any(y[:-1]<y[1:]) or y[0]-y[-1]>g[0]:
        return answer
    pos = np.asarray(state['y_R'],dtype=object) if integer_distance_units else _units(state['y_R'])
    pos = pos%g[3]
    # (33) consumes only r==0 and r<=Delta. Preserve both predicates before conversion.
    readiness = np.asarray([[float(x) if x<=h else float(h+1) for x in tau]])
    bank = _noise(p,3,0,p['experiment']['forecasts'])
    row,_ = _plan(p,g,_menu(n,m),_slopes(p),tick,y[None,:],np.asarray([o],dtype=float),readiness,pos[None,:],bank)
    answer['pairs'] = _pairs(row[0])
    # Ambient (-1,0) residuals have already taken the empty-matching branch.
    _admissible(p,answer['pairs'],tau)
    return answer


def _start(p,g,runs):
    st = p['initial_state']
    return (np.tile(_target(g,0)-_units(st['epsilon']),(runs,1)),np.tile(np.asarray(st['O'],dtype=float),(runs,1)),np.tile(np.asarray(st['tau_R'],dtype=float),(runs,1)),np.tile(_units(st['y_R']),(runs,1)))


def _scalar_cut(row,loads,period):
    n = len(row)
    line = sorted(range(n),key=lambda i:-row[i])
    if row[line[0]]-row[line[-1]]<=period:
        return [row[j] for j in line],[loads[j] for j in line]
    laps_res = [divmod(x,period) for x in row]
    q,h = divmod(sum(k for k,r in laps_res),n)
    ranks = sorted(range(n),key=lambda i:-laps_res[i][1])
    cut = n-h
    ranks = ranks[cut:]+ranks[:cut]
    lift = [(q+int(i<h))*period+laps_res[j][1] for i,j in enumerate(ranks)]
    _need(sum(lift)==sum(row) and lift[0]-lift[-1]<=period,'scalar cyclic lift')
    return lift,[loads[j] for j in ranks]


def _scalar_retire(p,eps,load):
    half,e,v = p['L']/2,p['E'],p['derived']['V']
    tau = half/e+p['A']*load
    travel,delay = 0.,0.
    for j in range(math.ceil(tau)):
        left = half-travel
        if left<=0 or load<=0:
            break
        speed = 1/(1/e+max(0.,p['A']*load/left*(2-1/left)))
        move = min(speed,left)
        after = load*((left-move)/left)**2
        delay += min(1.,tau-j)*p['mu']*max(0.,(eps+j*v-travel)/v)*(load-after)
        load,travel = after,travel+move
    return tau,p['c_M']*tau,delay


def _replay(p,rep,actions,blocks):
    n,m,h = p['N'],p['M'],p['Delta']
    unit,period = 1<<BITS,_unit(p['L'])
    st = p['initial_state']
    start = [_unit((n-1-j)*(p['L']/n)) for j in range(n)]
    v = p['derived']['V']
    inc = _unit(v)
    y = [a-_unit(b) for a,b in zip(start,st['epsilon'])]
    o,tau,pos = list(st['O']),list(st['tau_R']),[_unit(x) for x in st['y_R']]
    amounts = [0.]*5
    for ep,block in enumerate(blocks):
        t = ep*h
        pairs = [] if actions is None else actions[ep][rep]
        _admissible(p,pairs,tau)
        for k in range(h):
            x = [a%period for a in y]
            yy,oo = [],[]
            for j in range(n):
                delta = x[j-1]-x[j]
                s = (delta if delta>=0 else delta+period)/unit
                speed = p['E']*(1-p['lambda']*p['B']*s)
                keep = (1-speed/(p['L']/2))**2
                eps = (start[j]+(t+k)*inc-y[j])/unit
                amounts[0] += p['mu']*p['lambda']*s**2/(2*speed)
                amounts[1] += p['mu']*max(0.,eps/v)*o[j]*(1-keep)
                yy.append(y[j]+_unit(speed)+int(block[k,rep,j]))
                oo.append(max(0.,o[j]*keep)+p['lambda']*s)
            y,o = _scalar_cut(yy,oo,period)
        yy,oo = list(y),list(o)
        nt,nr = [max(x-h,0.) for x in tau],[0]*m
        for i,j in pairs:
            wanted = start[j]+(t+h)*inc
            r = (wanted-pos[i])%period
            trip = min(r,period-r)/unit/p['E']
            _need(trip<=h,'scalar insertion reachability')
            nt[i],agency,delay = _scalar_retire(p,(wanted-y[j])/unit,o[j])
            amounts[2] += p['c_M']*trip
            amounts[3] += agency
            amounts[4] += delay
            nr[i],yy[j],oo[j] = y[j],wanted,0.
        y,o = _scalar_cut(yy,oo,period)
        tau,pos = nt,nr
    return amounts


def _moments(values):
    n = len(values)
    mean = math.fsum(values)/n
    sd = math.sqrt(math.fsum((x-mean)**2 for x in values)/(n-1))
    return {'n':n,'mean_usd':mean,'sd_usd':sd,'se_usd':sd/math.sqrt(n)}


def _evaluate(inst):
    p = inst['parameters']
    cfg,n,m,h = p['experiment'],p['N'],p['M'],p['Delta']
    runs = cfg['held_out_pairs']
    g,menu,slopes = _geom(p),_menu(n,m),_slopes(p)
    _need(len(menu[0])==inst['construction']['stage']['all_available_matchings'],'complete dispatch menu')
    bank = _noise(p,3,0,cfg['forecasts'])
    y,o,tau,pos = _start(p,g,runs)
    by,bo = y.copy(),o.copy()
    costs,baseline = np.zeros((runs,5)),np.zeros((runs,5))
    actions,trace,blocks = [],[],[]
    for ep in range(cfg['epochs']):
        t = ep*h
        row,score = _plan(p,g,menu,slopes,t,y,o,tau,pos,bank,True)
        pairs = [_pairs(r) for r in row]
        for i in range(runs):
            _admissible(p,pairs[i],tau[i])
        eps = (_target(g,t)-y[0]).tolist()
        observed = {'epsilon':eps,'O':o[0].tolist(),'tau_R':tau[0].tolist(),'y_R':pos[0].tolist()}
        action = policy(inst,t,observed,True)
        _same(action,{'u':(tau[0]==0).astype(int).tolist(),'pairs':pairs[0]},'public dispatch replay')
        # Exact trace numerators are strings so ordinary JSON number readers retain precision.
        snapshot = dict(observed,epsilon=[hex(i) for i in eps],y_R=[hex(i) for i in observed['y_R']])
        trace.append({'tick':t,'state':snapshot,'distance_encoding':'signed hexadecimal numerator times 2^-1074 metres','action':action,'sampled_stage_plus_continuation':float(score[0])})
        actions.append(pairs)
        real = _noise(p,4,ep,runs)
        blocks.append(real)
        fy,fo,w,d = _roll(p,g,t,y,o,real)
        y,o,tau,pos,extra = _exchange(p,g,t,fy,fo,tau,pos,row)
        costs[:,0] += w
        costs[:,1] += d
        costs[:,2:] += extra
        by,bo,w,d = _roll(p,g,t,by,bo,real)
        baseline[:,0] += w
        baseline[:,1] += d
    policy_rows = [_replay(p,i,actions,blocks) for i in range(runs)]
    baseline_rows = [_replay(p,i,None,blocks) for i in range(runs)]
    _same(costs.tolist(),policy_rows,'scalar policy replay',2e-7,2e-11)
    _same(baseline.tolist(),baseline_rows,'scalar paired baseline',2e-7,2e-11)
    vals = [math.fsum(r) for r in policy_rows]
    refs = [math.fsum(r) for r in baseline_rows]
    step_floor = p['mu']*p['lambda']*p['L']**2/(2*p['E']*n)
    floor = cfg['epochs']*h*step_floor
    _need(all(r[0]>=floor-2e-7 for r in policy_rows+baseline_rows),'waiting cost floor')
    if n==2:
        _same(floor,270.,'two-service waiting floor')
    return {'component_order':list(COSTS),'policy_components_usd':policy_rows,'baseline_components_usd':baseline_rows,'policy_totals_usd':vals,'baseline_totals_usd':refs,'policy':_moments(vals),'baseline':_moments(refs),'paired_policy_minus_baseline':_moments([v-b for v,b in zip(vals,refs)]),'assignments_by_epoch_and_replication':actions,'first_trajectory':trace,'dispatches_checked':runs*cfg['epochs'],'substitutions':sum(len(a) for batch in actions for a in batch),'conditional_wait_floor_per_step_usd':step_floor,'conditional_wait_floor_four_hours_usd':floor}


def _alter(obj,path,value,drop=False):
    copy = obj.copy()
    key = path[0]
    if len(path)>1:
        copy[key] = _alter(obj[key],path[1:],value,drop)
    elif drop:
        del copy[key]
    else:
        copy[key] = value
    return copy


def _reject(fn,*args):
    try:
        fn(*args)
    except (KeyError,ValueError,TypeError,IndexError,ArithmeticError):
        return 1
    raise ValueError('invalid control accepted')


def _data_controls(inst):
    p = inst['parameters']
    missing = ['derived','initial_state']+['derived.'+k for k in ('S','V','f','O_eq','disturbance_law','schedule','deadheading')]+['initial_state.'+k for k in ('epsilon','O','tau_R','y_R')]
    for parent in ('schedule','disturbance_law','deadheading'):
        missing.extend('derived.'+parent+'.'+k for k in p['derived'][parent])
    count = 0
    for name in missing:
        count += _reject(_inspect,_alter(inst,('parameters',*name.split('.')),None,True))
    changes = [('N',float(p['N'])),('M',True),('Delta',1),('L',0),('E',0),('lambda',1.),('A',-1.),('B',0.),('sigma',0.),('mu',10.),('c_M',37.),('derived.S',0.),('derived.V',0.),('derived.f',0.),('derived.O_eq',0.),('derived.schedule.initial',p['derived']['schedule']['initial'][::-1]),('derived.schedule.increment',0.),('derived.disturbance_law.family','empirical'),('derived.disturbance_law.mean',1.),('derived.disturbance_law.variance',p['sigma']),('derived.disturbance_law.independent_across_steps',1),('derived.disturbance_law.independent_across_buses',False),('derived.deadheading.length',p['L']/2),('initial_state.O',[-1.]*p['N']),('initial_state.tau_R',[1e-14]*p['M']),('initial_state.epsilon',[0]),('initial_state.y_R',[0.]*p['M']),('experiment.training_paths',12),('experiment.epochs',1),('experiment.forecasts',1),('experiment.held_out_pairs',1),('experiment.seed',True),('experiment.perturb',0.),('fitted_vfa.early',[])]
    for name,v in changes:
        count += _reject(_inspect,_alter(inst,('parameters',*name.split('.')),v))
    for name,v in [('instance_id','small_04'),('size','bad'),('scale',True),('construction.model_id','wrong'),('construction.stage.assignments',0),('construction.witness.post_O',p['initial_state']['O']),('construction.witness.post_tau_R',[0.]*p['M']),('construction.witness.waiting_usd',0.),('construction.bounds.load_upper',0.)]:
        count += _reject(_inspect,_alter(inst,tuple(name.split('.')),v))
    suite = [_base(k,0) for k in FLEETS]
    counts = _roster(suite)
    count += _reject(_roster,suite[:-1])
    count += _reject(_roster,suite[:-1]+suite[:1])
    return {'invalid_data_and_roster_controls':count,'generated_tier_counts':counts}


def _geometry_controls():
    old = [5004000,-4999000]
    for trial in range(5):
        for i in (0,1):
            j = 1-i
            shift = 5000 if j==0 else 0
            if old[i]<old[j]-shift:
                old[i],old[j] = old[j]-shift,old[i]+shift
    _need(old[0]<old[1] or old[0]-old[1]>5000,'old pass-limit fixture')
    for length,row,want,indices in [(5000,[5004000,-4999000],[4000,1000],[0,1]),(100,[-185,40,55],[15,-45,-60],[0,2,1]),(100,[0,0],[0,0],[0,1]),(100,[100*(1<<90),7,-100*(1<<90)],[7,0,0],[1,0,2])]:
        y,o = _ordered(_units([row]),np.arange(len(row))[None,:],_unit(length))
        _need(y[0].tolist()==_units(want).tolist() and o[0].tolist()==indices and sum(y[0])==sum(_units(row)),'multi-lap winding and loads')
    p = _base('small_01',0)['parameters']
    g = _geom(p)
    giant = 5000*(1<<90)
    offset = _unit(giant//2)
    y,o = _ordered(_units([[giant,1250]]),np.asarray([[1.,4.]]),g[0])
    local = _units([[1250,0]])
    _need(float(giant//2+1250)==float(giant//2) and np.array_equal(y-offset,local) and o.tolist()==[[4.,1.]],'uncancelled residue regression')
    gaps = _gap(y,g[0])[0].tolist()
    _same(gaps,[3750.,1250.],'large-lap cyclic gaps',0,0)
    shifted = (g[0],g[1]+offset,g[2],g[3])
    shock = _units([[[0,3]]])
    yy,oo,w,d = _roll(p,shifted,0,y,o,shock)
    ly,lo,lw,ld = _roll(p,g,0,local,o,shock)
    _need(np.array_equal(yy-offset,ly) and np.array_equal(oo,lo) and np.array_equal(w,lw) and np.array_equal(d,ld),'translated next state and charges')
    speed = [p['E']*(1-p['lambda']*p['B']*s) for s in gaps]
    expected = sum(.5*p['mu']*p['lambda']*s*s/v for s,v in zip(gaps,speed))
    _same(float(w[0]),expected,'translated waiting cost')
    q = speed[0]/2500
    _same(float(d[0]),p['mu']*(1250/p['derived']['V'])*4*q*(2-q),'translated positive alighting delay')
    _same(_arc(y,shifted[1],g[3]).tolist(),[[1250.,0.]],'translated deadheading')
    gap1 = 1250+speed[0]-speed[1]-3
    _same(_gap(yy,g[0])[0].tolist(),[5000-gap1,gap1],'translated next-step gaps')
    return {'uncancelled_gaps_m':gaps,'next_step_gaps_m':_gap(yy,g[0])[0].tolist(),'large_lap_wait_usd':float(w[0]),'large_lap_alighting_usd':float(d[0])}


def _public_controls(inst):
    p = inst['parameters']
    n,m = p['N'],p['M']
    big = 10**400
    st = p['initial_state']
    available = [1]*m
    empty = {'u':available,'pairs':[]}
    # Positive tests on the actual public entry point. An overflow is a test failure.
    for sign in (-1,1):
        for exact in (False,True):
            park = [_unit(x) for x in st['y_R']] if exact else st['y_R']
            obs = dict(st,epsilon=[sign*(big<<BITS if exact else big)]*n,y_R=park)
            _same(policy(inst,0,obs,exact),empty,'huge signed observed deviation')
    for load in (big,-big):
        _same(policy(inst,0,dict(st,O=[load]*n)),empty,'huge load before conversion')
    tau = [big]+[0]*(m-1)
    mixed = dict(st,tau_R=tau)
    a = policy(inst,0,mixed)
    normal = policy(inst,0,dict(st,tau_R=[p['Delta']+1]+[0]*(m-1)))
    _same(a,normal,'large residual preserves both readiness predicates')
    _same(a['u'],[0]+[1]*(m-1),'mixed readiness')
    _same(policy(inst,0,dict(mixed,O=[big]*n)),{'u':a['u'],'pairs':[]},'mixed readiness on idle fallback')
    _same(policy(inst,0,dict(st,tau_R=[-.5]*m)),empty,'feasible ambient residual')
    # Integral metre positions make the translated values exact JSON integers.
    parks = [17+i*101 for i in range(m)]
    ref = policy(inst,0,dict(st,y_R=parks))
    for sign in (-1,1):
        moved = [x+sign*int(p['L'])*big for x in parks]
        _same(policy(inst,0,dict(st,y_R=moved)),ref,'unbounded metre position shift')
        exact = dict(st,epsilon=[0]*n,y_R=[x<<BITS for x in moved])
        _same(policy(inst,0,exact,True),ref,'unbounded exact position shift')
    rejected = _reject(policy,inst,0,dict(st,tau_R=[-big]*m))
    rejected += _reject(policy,inst,0,dict(st,tau_R=[-1]*m))
    for key in st:
        bad = list(st[key])
        bad[0] = True
        rejected += _reject(policy,inst,0,dict(st,**{key:bad}))
    return {'large_integer_decimal_exponent':400,'invalid_public_state_controls':rejected,'mixed_readiness':a['u']}


def _event_controls(inst):
    p = inst['parameters']
    n,m,h = p['N'],p['M'],p['Delta']
    g = _geom(p)
    y,o,tau,pos = _start(p,g,1)
    zero = np.zeros((h,1,n),dtype=object)
    act = np.full((1,m),-1,dtype=int)
    act[0,0] = 0
    target = _target(g,h)
    fy,fo,w,d = _roll(p,g,0,y,o,zero)
    yy,oo,tt,rr,cost = _exchange(p,g,0,fy,fo,tau,pos,act)
    witness = inst['construction']['witness']
    for key,val in [('pre_y',_metres(fy[0])),('pre_O',fo[0]),('post_epsilon',_metres(target-yy[0])),('post_O',oo[0]),('post_tau_R',tt[0]),('post_y_R',_metres(rr[0]))]:
        _same(val.tolist(),witness[key],'propagated witness '+key,3e-8,3e-12)
    _same(float(w[0]),witness['waiting_usd'],'witness waiting',3e-8)
    _same(float(d[0]),0.,'witness operating delay',3e-8)
    duration,agency,pax = _scalar_retire(p,float(_metres(target[0]-fy[0,0])),float(fo[0,0]))
    trip = abs(math.remainder(float(_metres(target[0]-pos[0,0])),p['L']))/p['E']
    _same(cost[0].tolist(),[p['c_M']*trip,agency,pax],'witness charges',3e-8)
    changed = zero.copy()
    changed[0,0,0] = _unit(-p['derived']['S']/10)
    gy,go,_,_ = _roll(p,g,0,y,o,changed)
    _,_,rt,rp,_ = _exchange(p,g,0,gy,go,tau,pos,act)
    _need(rp[0,0]==gy[0,0] and abs(rt[0,0]-duration)>1e-8,'different execution state for one commitment')
    _same(float(rt[0,0]),p['L']/(2*p['E'])+p['A']*float(go[0,0]),'outgoing load in duration')
    busy = tau.copy()
    busy[0,0] = 1e-14
    invalid = _reject(_exchange,p,g,0,fy,fo,busy,pos,act)
    invalid += _reject(_admissible,p,[[0,0],[0,1]],tau[0])
    invalid += _reject(_admissible,p,[[0,False]],tau[0])
    if m>1:
        duplicate = act.copy()
        duplicate[0,1] = 0
        invalid += _reject(_exchange,p,g,0,fy,fo,tau,pos,duplicate)
    _,keep,nt,nr,_ = _exchange(p,g,0,fy,fo,busy,pos,np.full_like(act,-1))
    _need(np.array_equal(keep,fo) and np.all(nt==0) and np.all(nr==0),'unassigned exchange branch')
    _same(_arc(_units([-p['L'],3.5*p['L']]),0,g[3]).tolist(),[0.,p['L']/2],'deadheading endpoints')
    return {'invalid_event_controls':invalid,'zero_shock_wait_usd':float(w[0]),'commitment_charges_usd':cost[0].tolist(),'same_commitment_durations':[duration,float(rt[0,0])]}


def _scope():
    return {'selected_model_id':MODEL,'selected_model':'Infinite-horizon dynamic bus substitution policy (20)–(29), with full-state Bellman equation (30), dynamics and costs (1)–(19), and Appendix A (34)–(40).','source_pages':list(PAGES),'full_selected_domain':False,'relation_to_physical_system':'Four-hour simulation of one homogeneous route under explicit event and cost conventions. No numerical bound on the infinite model or on a physical transit system follows.'}


def _result(inst,ev,checks):
    p = inst['parameters']
    measure = {'model_scope':_scope(),'evaluation_full_selected_domain':False,'steps':1440,'decision_epochs':24,'training_trajectories':50,'held_out_trajectories':12,'standard_error_usd':ev['policy']['se_usd'],'paired_standard_error_usd':ev['paired_policy_minus_baseline']['se_usd'],'precision_scope':'Nominal trajectory-level Monte Carlo precision conditional on the fitted slopes and fixed planning bank. Training, finite-forecast, generator, physical model and optimality errors are unquantified.','stage_dimensions':inst['construction']['stage'],'physical_envelope':inst['construction']['bounds']}
    evidence = {'policy_rule':'policy(instance,tick,state) uses all current state blocks. It scores every currently reachable partial matching using four fixed forecasts, Eq. (18) under the stated retirement convention, and joint post-insertion Eq. (32). Ties use row order, unused first, then ascending service. Pairs are zero-based. The rule uses an empty matching for nonphysical loads or residuals, loads above the invariant envelope with relative roundoff allowance 1e-13, unordered lifts, or absolute deviation above 10^120 metres. Current residuals at or below -1 are infeasible.','counter_design':'64-bit counter permutation. Stream 0 initializes training, 1 supplies training motion, 2 supplies training forecasts, 3 at epoch zero fixes online forecasts, and 4 supplies held-out motion shared within each pair. Origin is seed + stream*2^56 + epoch*2^28 modulo 2^64. A 52-bit midpoint uniform and cosine Box–Muller produce numerical normal draws.','seed':p['experiment']['seed'],'coefficients':p['fitted_vfa'],'evaluation':ev,'checks':checks}
    return {'status':'evaluated','claim':'statistical_policy_evaluation','objective_sense':'minimize','bound_scope':'four_hour_policy_experiment','value_scope':WINDOW,'value':ev['policy']['mean_usd'],'lower_bound':None,'upper_bound':None,'measurements':measure,'evidence':evidence}


def _report(proposal):
    for k,x in [('status','evaluated'),('claim','statistical_policy_evaluation'),('objective_sense','minimize'),('bound_scope','four_hour_policy_experiment'),('value_scope',WINDOW),('lower_bound',None),('upper_bound',None)]:
        _same(proposal[k],x,'statistical report header')
    measure = proposal['measurements']
    _same(measure['model_scope'],_scope(),'model domain')
    _same(measure['evaluation_full_selected_domain'],False,'evaluation domain')
    ev = proposal['evidence']['evaluation']
    _same(ev['component_order'],list(COSTS),'component labels')
    series = []
    for key in ('policy','baseline'):
        rows = ev[key+'_components_usd']
        _need(type(rows) is list and len(rows)==12 and all(_vector(r,5) and all(0<=v<1e100 for v in r) for r in rows),'five finite components per trajectory')
        vals = np.sum(np.asarray(rows,dtype=float),axis=1)
        sd = float(np.std(vals,ddof=1))
        stats = {'n':12,'mean_usd':float(np.mean(vals)),'sd_usd':sd,'se_usd':sd/math.sqrt(12)}
        _same(ev[key+'_totals_usd'],vals.tolist(),'trajectory totals',2e-7,2e-11)
        _same(ev[key],stats,'trajectory precision',2e-7,2e-11)
        series.append(vals)
    diff = series[0]-series[1]
    sd = float(np.std(diff,ddof=1))
    _same(ev['paired_policy_minus_baseline'],{'n':12,'mean_usd':float(np.mean(diff)),'sd_usd':sd,'se_usd':sd/math.sqrt(12)},'paired precision',2e-7,2e-11)
    _same(measure['paired_standard_error_usd'],sd/math.sqrt(12),'paired standard error',2e-7,2e-11)
    _same(measure['standard_error_usd'],float(np.std(series[0],ddof=1))/math.sqrt(12),'policy standard error',2e-7,2e-11)
    _same(proposal['value'],float(np.mean(series[0])),'finite-window mean',2e-7,2e-11)


def _report_controls(result):
    trials = [('claim','global_optimum'),('lower_bound',0.),('upper_bound',result['value']),('bound_scope','selected_source_model'),('measurements.model_scope.full_selected_domain',True),('measurements.evaluation_full_selected_domain',True),('value',result['value']+1.),('measurements.paired_standard_error_usd',result['measurements']['paired_standard_error_usd']+1.)]
    count = 0
    for path,val in trials:
        count += _reject(_report,_alter(result,tuple(path.split('.')),val))
    ev = result['evidence']['evaluation']
    for path,val in [(('policy_components_usd',11,4),ev['policy_components_usd'][11][4]+1.),(('baseline_totals_usd',0),ev['baseline_totals_usd'][0]+1.),(('paired_policy_minus_baseline','se_usd'),ev['paired_policy_minus_baseline']['se_usd']+1.)]:
        count += _reject(_report,_alter(result,('evidence','evaluation',*path),val))
    return count


def _experiment(inst):
    _inspect(inst)
    checks = _data_controls(inst)
    checks['geometry'] = _geometry_controls()
    checks['events'] = _event_controls(inst)
    checks['public_inputs'] = _public_controls(inst)
    result = _result(inst,_evaluate(inst),checks)
    _report(result)
    checks['rejected_report_controls'] = _report_controls(result)
    return result


def advance(instance,history):
    try:
        _need(type(history) is list and not history,'direct dispatch requires empty oracle history')
        result = _experiment(instance)
    except (ValueError,KeyError,TypeError,IndexError,ArithmeticError) as err:
        result = {'status':'unresolved','claim':None,'objective_sense':'minimize','bound_scope':'original_model','value':None,'lower_bound':None,'upper_bound':None,'evidence':{'reason':str(err)},'measurements':{'model_scope':_scope(),'evaluation_full_selected_domain':False}}
    return {'operation':'finish','result':result}


def verify(instance,proposal,history):
    try:
        _need(type(history) is list and not history,'unexpected oracle history')
        _inspect(instance)
        _report(proposal)
        p = instance['parameters']
        fitted = _fit(p,True)
        _same(p['fitted_vfa'],fitted,'reconstructed marginal updates and visits',3e-10,2e-10)
        for path in [('early',0),('visits',0,0)]:
            value = fitted
            for k in path:
                value = value[k]
            _reject(_same,_alter(p['fitted_vfa'],path,value+1),fitted,'corrupted fit',3e-10,2e-10)
        truth = _experiment(instance)
        _same(proposal,truth,'commitments, trace, charges, precision and controls',2e-7,2e-11)
        root = ('evidence','evaluation')
        first = truth['evidence']['evaluation']['assignments_by_epoch_and_replication'][0][0]
        for path,val in [(root+('assignments_by_epoch_and_replication',0,0),[] if first else [[0,0]]),(root+('first_trajectory',0,'state','epsilon',0),'0x1'),(('evidence','checks','geometry','uncancelled_gaps_m'),[0.,0.])]:
            _reject(_same,_alter(proposal,path,val),truth,'corrupted decision or geometric witness',2e-7,2e-11)
        return {'passed':True,'issues':[],'status':'verified','claim':truth['claim'],'objective_sense':'minimize','bound_scope':'four_hour_policy_experiment','value':truth['value'],'lower_bound':None,'upper_bound':None,'measurements':truth['measurements'],'evidence':truth['evidence']}
    except (ValueError,KeyError,TypeError,IndexError,ArithmeticError) as err:
        return {'passed':False,'issues':[str(err)]}


def verify_suite(instances,proposals,histories):
    try:
        _need(all(type(x) is list and len(x)==10 for x in (instances,proposals,histories)),'ten aligned actual records')
        counts = _roster(instances)
        for inst,proposal,history in zip(instances,proposals,histories):
            rec = verify(inst,proposal,history)
            _need(rec['passed'],inst['instance_id']+' '+', '.join(rec['issues']))
        return {'passed':True,'issues':[],'actual_tier_counts':counts,'distinct_mathematical_instances':10}
    except (ValueError,KeyError,TypeError,IndexError,ArithmeticError) as err:
        return {'passed':False,'issues':[str(err)]}

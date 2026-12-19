import hashlib
from fractions import Fraction as F
from math import ceil, floor, gcd, isfinite, isqrt, nextafter, ulp
from bisect import bisect_right

MODEL = 'ea7e242d678f9b8fa7aa969d3a5b660c2a247da5edb212a9be89eec44286ac4b'
ROSTER = {'small_01':(1,3),'small_02':(2,2),'small_03':(3,3),'medium_01':(4,5),'medium_02':(5,4),'medium_03':(6,5),'medium_04':(7,4),'large_01':(8,7),'large_02':(12,6),'large_03':(16,7)}
PRIMARY = ('system_index','resource_count','job_type_count','incidence','holding_cost','discount_rate','probability_space','service_laws','base_interarrival_laws','derived','moment_radius','arrival_rate_family','initial_queue_law')
REFS = {'interarrival_time':{'base':'base_interarrival_laws','rates':'arrival_rate_family'},'service_epochs':{'increments':'service_laws','origin':0},'service_count':{'epochs':'derived.service_epochs'},'arrival_epochs':{'increments':'derived.interarrival_time','origin':0},'arrival_count':{'epochs':'derived.arrival_epochs'}}
VECTORS = ('service_rate','service_cv','interarrival_cv','arrival_limit','resource_load','traffic_deviation_limit','initial_limit')
FAMILY = 'predecessor_binary_tree_in_decimal_time_units'
ORIGIN = 'Synthetic network data from the supplied predecessor construction. The paper supplies equations and policies. The coordinate prefixes are deterministic experimental witnesses.'
ANCESTOR = 'At zero and after all arrivals and completions at a physical epoch, select the inclusion-maximal nonempty types, breaking equal-support ties by lowest source index. Give each selected FIFO head unit effort on every required resource. Preempt and resume unfinished heads. Integrate these indicators for T and use (1) for I.'
DYNAMIC = 'At zero and each review, compute the workload LP target by cheapest subtree covers, choosing the node on a price tie. With no count above its target ceiling, use ancestor priority until the first primitive epoch. Otherwise freeze the ceilings and set L to the maximum target deficit divided by its type arrival rate over types at or below their ceiling. Among disjoint occupied actions covering every backlogged resource, maximize (21), preferring the ancestor on a tie. Dispatch before consulting future increments. Reallocate after each batch of simultaneous events. Review at the later of the first primitive epoch and the L timer. At a common time, credit old FIFO service and all arrivals before reviewing. Use preempt-resume service.'
COLUMNS = ['end_time_pair','action_on_preceding_interval','arrivals_at_end','completions_at_end','review_due_after_updates']
COORD = 'At stream (j,n), z=(1+(seed+11*j+7*n+3*n*n+13*service_flag) mod 17)/8 with one-based j,n. Use U=1-exp(-z). All systems share the coordinate. Only the base-arrival increment is divided by the system rate.'
CLOCK = 'encoded physical time; multiply times and cumulative efforts by k for frozen physical units'
PAGES = [3,8,9,10,11,12,13,14,15,16,17,20,21,22]


def scope():
    return {'selected_model_id':MODEL,'selected_model':'Finite-r diffusion-scaled stochastic scheduling control problem (13), with (1), (2), (3), (4a)-(4c), (7c) and (8c).','source_pages':PAGES.copy(),'full_selected_domain':True,'relation_to_physical_system':'Equation (13) evaluates the finite physical renewal network using Q(r²t)/r. Its clock change is exact. The Brownian workload limit by itself gives no numerical finite-r bound.'}


def need(ok, label):
    if not ok:
        raise ValueError(label)


def budget(obj):
    pending = [(obj,0)]
    total = 0
    while pending:
        x,level = pending.pop()
        total += 1
        need(total<=120000 and level<=22,'JSON work budget')
        if type(x) is dict:
            need(len(x)<=128 and all(type(k) is str and len(k)<=256 for k in x),'JSON object budget')
            pending.extend((v,level+1) for v in x.values())
        elif type(x) is list:
            need(len(x)<=512,'JSON array budget')
            pending.extend((v,level+1) for v in x)
        elif type(x) is int:
            need(x.bit_length()<=4096,'integer budget')
        elif type(x) is float:
            need(isfinite(x),'nonfinite scalar')
        elif type(x) is str:
            need(len(x)<=8192,'string budget')
        else:
            need(x is None or type(x) is bool,'finite JSON required')


def number(x):
    need(type(x) is int or (type(x) is float and isfinite(x)),'expected finite JSON number')
    return F(str(x))


def array(x,n,label):
    need(type(x) is list and len(x)==n,label)
    return x


def fields(x,keys,label,exact=False):
    need(type(x) is dict and all(k in x for k in keys),label)
    if exact:
        need(len(x)==len(keys),label)
    return x


def pair(z):
    z = F(z)
    return [z.numerator,z.denominator]


def rational(x):
    a,b = array(x,2,'expected rational pair')
    need(type(a) is int and type(b) is int and b>0 and gcd(a,b)==1,'expected reduced signed rational')
    return F(a,b)


def match(x,ref,label):
    if isinstance(ref,F):
        need(number(x)==ref,label)
    elif type(ref) is list:
        for a,b in zip(array(x,len(ref),label),ref):
            match(a,b,label)
    elif type(ref) is dict:
        fields(x,ref,label,True)
        for k in ref:
            match(x[k],ref[k],label+'.'+k)
    else:
        need(type(x) is type(ref) and x==ref,label)


def extent(xs):
    return [min(xs),max(xs)]


def ids(js):
    return [j+1 for j in js]


def law_moments(z,radius):
    fields(z,['kind'],'marginal law')
    if z['kind']=='exponential':
        fields(z,['kind','mean'],'exponential record',True)
        m = number(z['mean'])
        need(m>0 and radius*m<=1,'service/base mean or open MGF radius')
        return m,m*m
    fields(z,['kind','values','probabilities'],'atomic record',True)
    xs = z['values']
    need(z['kind']=='atoms' and type(xs) is list and 1<=len(xs)<=128,'atomic support budget or kind')
    xs = [number(x) for x in xs]
    ps = [number(p) for p in array(z['probabilities'],len(xs),'atomic masses')]
    need(xs[0]>0 and all(a<b for a,b in zip(xs,xs[1:])),'strictly increasing positive atoms')
    need(min(ps)>0 and sum(ps)==1,'invalid probability distribution')
    m = sum(x*p for p,x in zip(ps,xs))
    return m,sum(p*(x-m)**2 for p,x in zip(ps,xs))


def rate_record(z):
    fields(z,'abc','three rate coefficients',True)
    a,b,c = (number(z[k]) for k in 'abc')
    need(a>0,'nonpositive limiting arrival rate')
    vertex = max(F(1),-b/(2*a))**2
    for s in {floor(vertex),ceil(vertex)}:
        v = a*s+c
        if b==0:
            positive = v>0
        elif b<0:
            positive = v>0 and v*v>s*b*b
        else:
            positive = v>=0 or s*b*b>v*v
        need(positive,'rate nonpositive at an integer system index')
    return a,b,c


def architecture(mat,n,m):
    rows = []
    for row in array(mat,n,'incidence row count'):
        array(row,m,'incidence column count')
        need(all(type(v) is int and v in (0,1) for v in row),'incidence entry domain')
        rows.append({j for j,v in enumerate(row) if v})
    cols = [{i for i,g in enumerate(rows) if j in g} for j in range(m)]
    need(all(rows) and all(cols),'empty support')
    for i,g in enumerate(rows):
        need(all(i==k or not g<=h for k,h in enumerate(rows)),'redundant resource')
    for j,g in enumerate(cols):
        need(all(not g&h or g<=h or h<=g for h in cols[:j]),'crossing collaborating sets')
    seen = {0}
    pending = [0]
    while pending:
        j = pending.pop()
        new = set().union(*(rows[i] for i in cols[j]))-seen
        seen.update(new)
        pending.extend(new)
    need(len(seen)==m,'disconnected job-type graph')
    return rows,cols


def read_base(p):
    fields(p,PRIMARY,'missing direct parameter field')
    d = fields(p['derived'],list(REFS)+list(VECTORS),'missing nested derived field')
    n,m,r = (p[k] for k in ('resource_count','job_type_count','system_index'))
    need(all(type(v) is int and v>=1 for v in (n,m,r)) and n<=32 and m<=64 and r<=1000000,'dimension or system-index domain')
    rows,cols = architecture(p['incidence'],n,m)
    match(p['probability_space'],{'kind':'completed_uniform_product'},'common complete independent-coordinate space')
    for k in REFS:
        match(d[k],REFS[k],'derived.'+k)
    h = [number(x) for x in array(p['holding_cost'],m,'holding cost dimension')]
    delta,radius = number(p['discount_rate']),number(p['moment_radius'])
    need(min(h)>0 and min(delta,radius)>0,'positive holding costs, discount and radius required')
    service = [law_moments(z,radius) for z in array(p['service_laws'],m,'service laws')]
    arrival = [law_moments(z,radius) for z in array(p['base_interarrival_laws'],m,'arrival laws')]
    need(all(mean==1 for mean,var in arrival),'unit base-interarrival mean')
    rates = [rate_record(z) for z in array(p['arrival_rate_family'],m,'arrival rate family')]
    mu = [1/mean for mean,var in service]
    scv = [var/mean**2 for mean,var in service]
    acv = [var for mean,var in arrival]
    for k,values in [('service_rate',mu),('service_cv',scv),('interarrival_cv',acv)]:
        need([rational(z) for z in array(d[k],m,k)]==values,'incorrect derived.'+k)
    match(d['arrival_limit'],[a for a,b,c in rates],'limiting arrival rates')
    loads,heavy = [],set()
    array(d['traffic_deviation_limit'],n,'traffic limit dimension')
    for i,z in enumerate(array(d['resource_load'],n,'load dimension')):
        coeff = tuple(sum(rates[j][t]/mu[j] for j in rows[i]) for t in range(3))
        fields(z,'abc','rational load coefficients',True)
        need(tuple(rational(z[k]) for k in 'abc')==coeff,'incorrect resource-load polynomial')
        loads.append(coeff)
        a,b,c = coeff
        if a<1 or (a==1 and b<0):
            match(d['traffic_deviation_limit'][i],'-infinity','light-resource classification')
        else:
            need(a==1 and b==0,'positive infinite scaled load limit')
            need(rational(d['traffic_deviation_limit'][i])==c,'heavy-resource deviation')
            heavy.add(i)
    need(bool(heavy),'no heavy resource')
    atoms = fields(p['initial_queue_law'],['atoms'],'joint initial law',True)['atoms']
    need(type(atoms) is list and 1<=len(atoms)<=128,'initial atom count')
    limits = array(d['initial_limit'],len(atoms),'initial limit row count')
    joint = []
    for z,limit in zip(atoms,limits):
        fields(z,['probability','limit','offset'],'joint initial record',True)
        mass = number(z['probability'])
        x = [number(v) for v in array(z['limit'],m,'joint limit dimension')]
        off = array(z['offset'],m,'joint offset dimension')
        need(mass>0 and min(x)>=0 and all(type(v) is int and v>=0 for v in off),'joint atom domain')
        match(limit,x,'derived joint limit and atom order')
        need(all(v==0 or cols[j]&heavy for j,v in enumerate(x)),'nonzero light-only limiting queue')
        joint.append((mass,x,[floor(r*v)+k for v,k in zip(x,off)]))
    need(sum(row[0] for row in joint)==1,'joint atom probabilities')
    return dict(n=n,m=m,r=r,rows=rows,cols=cols,h=h,delta=delta,radius=radius,mu=mu,rates=rates,loads=loads,heavy=heavy,joint=joint,scv=scv,acv=acv)


def maximal(cols,q):
    occupied = sorted((j for j in range(len(q)) if q[j]>0),key=lambda j:(-len(cols[j]),j))
    active,busy = [],set()
    for j in occupied:
        if busy.isdisjoint(cols[j]):
            active.append(j)
            busy.update(cols[j])
    return sorted(active)


def read_instance(inst):
    fields(inst,['instance_id','parameters','construction','size','scale'],'benchmark envelope')
    name = inst['instance_id']
    need(type(name) is str and name in ROSTER,'unregistered ID')
    n,r = ROSTER[name]
    m = 2*n-1
    match(inst['size'],name.split('_')[0],'reserved tier')
    match(inst['scale'],n,'reserved scale')
    p,c = inst['parameters'],inst['construction']
    fields(c,['family','provenance','witness_seed'],'construction binding')
    match(c['family'],FAMILY,'reserved family')
    fields(p,PRIMARY,'reserved primary paths')
    for key,ref in [('system_index',r),('resource_count',n),('job_type_count',m)]:
        match(p[key],ref,'reserved '+key)
    budget(inst)
    b = read_base(p)
    suffix = int(name[-2:])
    old_mu = F(4+suffix,4)
    k = {1:F(1),2:F(4,3),3:F(8,7),4:F(1)}[suffix]
    mu,slack = k*old_mu,F(1,2) if suffix%2 else F(1,4)
    need(b['delta']==k*old_mu/2 and b['radius']==1,'discount or moment witness')
    units = {'frozen_time_per_encoded_time':pair(k),'frozen_cost_per_encoded_cost':pair(k),'frozen_service_rate':pair(old_mu),'frozen_service_mean':pair(1/old_mu),'frozen_discount_rate':pair(old_mu/2),'frozen_arrival_coefficients':'divide each encoded a,b,c by frozen_time_per_encoded_time','frozen_holding_cost':'holding_cost'}
    match(p['frozen_units'],units,'rational physical-unit interpretation')
    for key,ref in [('clock_multiplier',k),('old_cost_per_new_cost',k),('old_service_rate',old_mu)]:
        need(rational(c[key])==ref,'construction unit factor '+key)
    match(c['provenance'],ORIGIN,'synthetic input provenance')
    match(c['source_pages'],[3,8,9,10,11,12,13,14],'construction page binding')
    match(c['primitive_epochs'],80,'witness prefix size')
    seed = c['witness_seed']
    need(type(seed) is int and 0<=seed<65521,'witness seed')
    for rec in p['service_laws']:
        match(rec,{'kind':'exponential','mean':1/mu},'frozen service law')
    for rec in p['base_interarrival_laws']:
        match(rec,{'kind':'exponential','mean':F(1)},'frozen base-arrival law')
    parents,children,spans,shares = [],[],[],[]
    stack = [(0,n,None,0)]
    while stack:
        left,end,parent,depth = stack.pop()
        j = len(spans)
        need(b['cols'][j]==set(range(left,end)),'frozen preorder incidence')
        spans.append((left,end))
        parents.append(parent)
        children.append([])
        if parent is not None:
            children[parent].append(j)
        leaf = end-left==1
        share = F(1,2**(depth+int(not leaf)))
        shares.append(share)
        expected = (old_mu*share,F(0),-old_mu*share*slack)
        need(tuple(v/k for v in b['rates'][j])==expected,'frozen rate sequence')
        if not leaf:
            mid = (left+end)//2
            stack.extend([(mid,end,j,depth+1),(left,mid,j,depth+1)])
    need(len(spans)==m and all(row==(1,0,-slack) for row in b['loads']) and len(b['heavy'])==n,'frozen size or traffic regime')
    x = [F((j+suffix)%3,4) for j in range(m)]
    h = [1+F((3*j+suffix)%9,4) for j in range(m)]
    q = [floor(r*v) for v in x]
    need(b['joint']==[(1,x,q)] and b['h']==h,'frozen costs or initial law')
    match(p['initial_queue_law']['atoms'][0]['offset'],[0]*m,'frozen initial offsets')
    leaves = [spans.index((i,i+1)) for i in range(n)]
    alternatives = [[1],ids(leaves)]
    match(c['parent_type'],[None if j is None else j+1 for j in parents],'declared parent structure')
    match(c['limiting_class_load'],[pair(v) for v in shares],'declared load shares')
    match(c['initial_counts'],q,'initial count witness')
    match(c['first_ancestor_dispatch'],ids(maximal(b['cols'],q)),'initial action witness')
    match(c['all_present_alternatives'],alternatives,'all-present witness')
    for act in alternatives:
        need(all(sum(j+1 in act for j in row)==1 for row in b['rows']),'capacity and coverage in all-present witness')
    ranges = {key:extent([z[t] for z in b['rates']]) for t,key in enumerate('abc')}
    ranges.update(service_mean=[1/mu]*2,base_mean=[F(1)]*2,holding=extent(h),initial_limit=extent(x),all_system_arrival_enclosure=[min(a+c0 for a,bb,c0 in b['rates']),max(a for a,bb,c0 in b['rates'])])
    match(c['ranges'],ranges,'extrema from actual parameters')
    lam = [a+c0/r for a,bb,c0 in b['rates']]
    b.update(name=name,parent=parents,kids=children,spans=spans,leaves=leaves,lam=lam,x=x,q=q,seed=seed,k=k,old_mu=old_mu,ranges=ranges)
    return b


def totals(b,q):
    return [sum(q[j] for j in row) for row in b['rows']]


def layer_cover(b,mask,prices):
    # Shortest path on leaf boundaries. Only disjoint intervals within the active layer can be used.
    best = [None]*(len(mask)+1)
    best[-1] = (F(0),())
    for i in reversed(range(len(mask))):
        if not mask[i]:
            best[i] = best[i+1]
        else:
            candidates = []
            for j,(left,end) in enumerate(b['spans']):
                if left==i and all(mask[i:end]) and best[end] is not None:
                    cost,suffix = best[end]
                    candidates.append((prices[j]+cost,(j,)+suffix))
            need(bool(candidates),'leaf layer has no cover')
            best[i] = min(candidates)
    return best[0]


def split(b,w,prices,certificate=False):
    target = [F(0)]*b['m']
    previous = F(0)
    for level in sorted(set(w)):
        if level>previous:
            cost,active = layer_cover(b,[v>=level for v in w],prices)
            for j in active:
                target[j] += level-previous
        previous = level
    need(totals(b,target)==w and min(target)>=0,'workload primal feasibility')
    val = sum(q*c for q,c in zip(target,prices))
    dual = []
    if certificate:
        mask = [True]*b['n']
        price,_ = layer_cover(b,mask,prices)
        dual = [F(0)]*b['n']
        for i in sorted(range(b['n']),key=lambda i:(w[i],i)):
            mask[i] = False
            after,_ = layer_cover(b,mask,prices)
            dual[i] = price-after
            price = after
        need(all(sum(dual[i] for i in col)<=v for col,v in zip(b['cols'],prices)),'workload dual feasibility')
        need(val==sum(v*y for v,y in zip(w,dual)),'workload duality gap')
    return target,val,dual


def new_review(b,q):
    target,_,_ = split(b,totals(b,q),b['h'])
    ceilings = [ceil(x) for x in target]
    if all(x<=y for x,y in zip(q,ceilings)):
        return None,None
    deficit = max((target[j]-q[j])/b['lam'][j] for j in range(len(q)) if q[j]<=ceilings[j])
    need(deficit>0,'positive time to reach target')
    return ceilings,deficit


def dispatch(b,q,th):
    cols = b['cols']
    demand = {i for i,row in enumerate(b['rows']) if any(q[j]>0 for j in row)}
    if th is None:
        chosen = maximal(cols,q)
    else:
        # Enumerate exactly the covers of backlogged resources in this subtree.
        # At the largest frozen all-present tree there are 677 full covers.
        def covers(j):
            if cols[j].isdisjoint(demand):
                return [()]
            choices = [(j,)] if q[j]>0 else []
            if b['kids'][j]:
                left,right = b['kids'][j]
                a,c = covers(left),covers(right)
                choices.extend(x+y for x in a for y in c)
            return choices
        options = covers(0)
        need(bool(options),'no heavy-work-conserving allocation')
        def ordering(js):
            excess = sum(len(cols[j]) for j in js if q[j]>th[j])
            return -excess,-sum(len(cols[j]) for j in js),js
        chosen = list(min(options,key=ordering))
    need(all(q[j]>0 for j in chosen),'processing empty FIFO buffer')
    need(all(sum(j in row for j in chosen)==int(i in demand) for i,row in enumerate(b['rows'])),'resource coverage or collaboration')
    return chosen


def pole(forward,back,eta):
    # Smaller zero of back*x^2-(forward+back+eta)*x+forward in (0,1).
    total = forward+back+eta
    den = forward.denominator*back.denominator*total.denominator
    a,c,t = int(back*den),int(forward*den),int(total*den)
    grid = 2**190
    lo,hi = 0,grid
    while hi-lo>1:
        mid = (lo+hi)//2
        sign = a*mid*mid-t*mid*grid+c*grid*grid
        if sign==0:
            return F(mid,grid),F(mid,grid)
        if sign>0:
            lo = mid
        else:
            hi = mid
    return F(lo,grid),F(hi,grid)


def compact(lo,hi):
    need(lo<=hi,'independent interval reversed')
    grid = 10**43
    return F(floor(lo*grid),grid),F(ceil(hi*grid),grid)


def populations(lam,mu,eta,q):
    al,au = pole(lam,mu,eta)
    bl,bu = pole(mu,lam,eta)
    need(0<al<=au<1 and 0<bl<=bu<1,'discounted hitting probabilities')
    def reflected(a,b,n):
        return a/(1-a)+sum(1-b**i for i in range(1,n+1))
    def enclosure(n):
        return compact(reflected(al,bu,n),reflected(au,bl,n))
    def free(a,b):
        return reflected(a,b,q)-a*b**(q+1)/(1-a*b)
    val = enclosure(q)
    prev,nxt = enclosure(max(0,q-1)),enclosure(q+1)
    death = mu if q else F(0)
    scale = eta+lam+death
    need(scale*val[0]<=eta*q+lam*nxt[1]+death*prev[1] and scale*val[1]>=eta*q+lam*nxt[0]+death*prev[0],'discounted birth-death balance')
    return val,compact(free(al,bu),free(au,bl))


def certificates(b,factor):
    r = b['r']
    mu,delta = b['mu'][0]/factor,b['delta']/factor
    eta = delta/(r*r)
    lam = [z/factor for z in b['lam']]
    chains,nodes = [],[]
    lower = F(0)
    for j,g in enumerate(b['cols']):
        path = [a for a,G in enumerate(b['cols']) if g<=G]
        chain,_ = populations(sum(lam[a] for a in path),mu,eta,sum(b['q'][a] for a in path))
        _,free = populations(lam[j],mu,eta,b['q'][j])
        parent = b['parent'][j]
        before = (0,0) if parent is None else chains[parent]
        chains.append(chain)
        nodes.append((max(F(0),chain[0]-before[1]),chain[1]-before[0]))
        lower += b['h'][j]*max(F(0),free[0])
    div = delta*r
    ancestor = [sum(c*v[t] for c,v in zip(b['h'],nodes))/div for t in range(2)]
    wl,wu = ([chains[j][t] for j in b['leaves']] for t in range(2))
    _,_,dual = split(b,wl,b['h'],True)
    safe = sum(y*(a if y>=0 else z) for y,a,z in zip(dual,wl,wu))
    _,negative_max,_ = split(b,wu,[-v for v in b['h']],True)
    dynamic = [max(lower,safe)/div,-negative_max/div]
    optimum = [lower/div,ancestor[1]]
    if b['m']==1:
        grid = 10**60
        root = isqrt(19*grid*grid)
        analytic = ((F(root,grid)-2)*2/3,(F(root+1,grid)-2)*2/3)
        need(ancestor[0]<=analytic[1] and analytic[0]<=ancestor[1],'one-buffer closed form disagreement')
        optimum = [min(ancestor[0],analytic[0]),max(ancestor[1],analytic[1])]
    bands = {'optimum':optimum,'ancestor_policy':ancestor,'dynamic_policy':dynamic}
    need(all(0<=a<=z for a,z in bands.values()),'unproved or reversed cost enclosure')
    return dict(bands=bands,eta=eta,chains=chains,nodes=nodes,free=lower/div,dual=dual)


def out(z,upper):
    x = float(z)
    for step in range(4):
        need(isfinite(x),'endpoint outside finite JSON range')
        if (min(F(x),number(x))>=z if upper else max(F(x),number(x))<=z):
            return x
        x = nextafter(x,float('inf') if upper else -float('inf'))
    raise ValueError('outward conversion failed')


def interval(z):
    return [out(z[0],False),out(z[1],True)]


def tolerance(z):
    return 16*F(ulp(max(1.0,float(abs(z)))))+(1+abs(z))/10**21


def check_band(raw,expected,label):
    x,y = array(raw,2,label)
    l,u = number(x),number(y)
    a,b = expected
    need(0<=l<=u and max(F(x),l)<=a and min(F(y),u)>=b,label+' inward endpoint')
    err = max(a-min(l,F(x)),max(u,F(y))-b)
    need(err<=tolerance(b),label+' does not reproduce the stated certificate')
    return err


def fixture_clocks(b):
    def prefix(j,is_service):
        mean = 1/b['mu'][j] if is_service else 1/b['lam'][j]
        result = [F(0)]
        for n in range(1,82):
            numerator = 1+(b['seed']+11*(j+1)+(3*n+7)*n+13*int(is_service))%17
            result.append(result[-1]+mean*F(numerator,8))
        return result
    return [[prefix(j,mode) for j in range(b['m'])] for mode in (False,True)]


def walk(b,clocks,dynamic,limit):
    arrival,service = clocks
    m,n = b['m'],b['n']
    q = list(b['q'])
    efforts,last_idle = [F(0)]*m,[F(0)]*n
    na,nd = [0]*m,[0]*m
    records = []
    t = F(0)
    due,first_seen = dynamic,False
    thresholds,deadline = None,None
    epochs,reviews,ties,timers,preemptions = 0,0,0,0,0
    old_action,old_departed = set(),set()
    for step in range(2*limit):
        if epochs==limit:
            break
        if due:
            thresholds,L = new_review(b,q)
            deadline = None if L is None else t+L
            first_seen = False
            reviews += 1
        active = dispatch(b,q,thresholds)
        preemptions += len(old_action-set(active)-old_departed)
        # The allocation was chosen using only q and the target from the last review.
        clocks_next = [arrival[j][na[j]+1] for j in range(m)]
        clocks_next.extend(t+service[j][nd[j]+1]-efforts[j] for j in active)
        if deadline is not None and first_seen:
            clocks_next.append(deadline)
        end = min(clocks_next)
        dt = end-t
        need(dt>0,'nonincreasing physical calendar')
        for j in active:
            efforts[j] += dt
        idle = [end-v for v in totals(b,efforts)]
        for i,row in enumerate(b['rows']):
            inc = idle[i]-last_idle[i]
            need(inc==(0 if row.intersection(active) else dt),'resource time balance')
            need((inc>0)==all(q[j]==0 for j in row),'heavy idle biconditional')
        anew = [bisect_right(v,end)-1 for v in arrival]
        dnew = [bisect_right(v,u)-1 for v,u in zip(service,efforts)]
        A = [j for j in range(m) if anew[j]!=na[j]]
        D = [j for j in range(m) if dnew[j]!=nd[j]]
        need(all(anew[j]==na[j]+1 for j in A) and all(j in active and dnew[j]==nd[j]+1 for j in D),'primitive epoch attribution')
        for j in range(m):
            need(arrival[j][anew[j]]<=end<arrival[j][anew[j]+1],'arrival bracket')
            need(service[j][dnew[j]]<=efforts[j]<service[j][dnew[j]+1],'FIFO service bracket')
        q = [b['q'][j]+anew[j]-dnew[j] for j in range(m)]
        need(min(q)>=0,'negative queue after simultaneous updates')
        primitive = bool(A or D)
        epochs += int(primitive)
        ties += int(len(A)+len(D)>1)
        timers += int(not primitive)
        first_seen = first_seen or primitive
        due = bool(dynamic and first_seen and (deadline is None or end>=deadline))
        records.append([pair(end),ids(active),ids(A),ids(D),due])
        old_action,old_departed = set(active),set(D)
        na,nd,t,last_idle = anew,dnew,end,idle
    need(epochs==limit,'incomplete primitive prefix')
    trace = dict(events=records,primitive_epochs=epochs,reviews_started=reviews,final_queue=q,final_effort=[pair(v) for v in efforts],final_idle=[pair(v) for v in last_idle])
    stats = dict(primitive_epochs=epochs,reviews_started=reviews,simultaneous_epochs=ties,timer_only_epochs=timers,unfinished_heads_preempted=preemptions,encoded_time=pair(t),arrivals=sum(na),completions=sum(nd),final_queue=q)
    return trace,stats


def header(pr,one):
    match(pr['objective_sense'],'minimize','objective sense')
    match(pr['bound_scope'],'original_model','finite-system scope')
    match(pr['claim'],'global_optimum' if one else 'certified_bounds','unsupported claim')
    match(pr['status'],'optimal' if one else 'bounded','proposal status')


def check_report(b,pr,encoded,frozen,mis):
    one = b['m']==1
    header(pr,one)
    e = pr['evidence']
    ms = pr['measurements']
    match(ms['model_scope'],scope(),'full physical model')
    for key,v in [('native_calls',0),('statistical_sample_size',0),('resources',b['n']),('buffers',b['m']),('system_index',b['r']),('incidence_ones',sum(len(g) for g in b['rows'])),('heavy_resources',ids(sorted(b['heavy']))),('frozen_selected_arrival_rates',[pair(a/b['k']) for a in b['lam']])]:
        match(ms[key],v,'measurement '+key)
    for key,v in [('ancestor_rule',ANCESTOR),('dynamic_rule',DYNAMIC),('prefix_clock',CLOCK),('coordinate_rule',COORD),('event_columns',COLUMNS),('primary_units','instance_parameters'),('frozen_cost_per_encoded_cost',pair(b['k'])),('condition_26',True),('condition_27_for_selector',mis==0),('initial_alignment_limit_sup_norm',pair(mis)),('value_scope','unique FIFO optimum' if one else 'outward upper bound on the minimum from ancestor priority')]:
        match(e[key],v,'policy or evidence '+key)
    errors = []
    for tag,calc in [('frozen',frozen),('encoded',encoded)]:
        match(e[tag+'_killing_rate'],pair(calc['eta']),tag+' physical killing rate')
        raw = fields(e[tag+'_intervals'],calc['bands'],tag+' interval types',True)
        for key,z in calc['bands'].items():
            errors.append(check_band(raw[key],z,tag+' '+key))
        value = number(e[tag+'_value'])
        if tag == 'encoded':
            need(value == number(pr['value']), 'primary cost must equal the current input cost')
        low,high = map(number,raw['optimum'])
        need(low<=value<=high,tag+' value outside enclosure')
        if one:
            a,u = calc['bands']['optimum']
            need(abs(value-(a+u)/2)<=tolerance(u),tag+' one-buffer value')
        else:
            need(value==high,tag+' primary value must be the upper endpoint')
    for key,values in [('expected_path_counts',encoded['chains']),('expected_class_counts_ancestor',encoded['nodes'])]:
        for raw,z in zip(array(e[key],b['m'],key),values):
            errors.append(check_band(raw,z,key))
    outer = [pr['lower_bound'],pr['upper_bound']]
    need(list(map(number,outer))==list(map(number,e['encoded_intervals']['optimum'])),'primary endpoints must use instance parameter units')
    errors.append(check_band(outer,encoded['bands']['optimum'],'primary objective'))
    return max(errors)


def probe_base(p):
    need(type(p) is dict and all(k not in p for k in ('parameters','instance_id','frozen_units')),'supplementary parameters only')
    budget(p)
    return read_base(p)


def transform(law,s,second):
    if law['kind']=='exponential':
        return 1/(1+s*number(law['mean']))
    value = F(0)
    for p,x in zip(law['probabilities'],law['values']):
        y = s*number(x)
        den = 1+y
        if second:
            den += y*y/2
        value += number(p)/den
    return value


def renewal_certificate(p,b):
    # A rational upper approximation to sqrt(r) also permits tightening the actual selected rate.
    r = b['r']
    grid = 10**30
    root = isqrt(r*grid*grid)
    sl = F(root,grid)
    su = sl if sl*sl==r else F(root+1,grid)
    eta = b['delta']/(r*r)
    terms = []
    left,right = [F(0),F(0)],[F(0),F(0)]
    for j,(a,beta,c) in enumerate(b['rates']):
        rate_hi = a+max(beta,0)+max(c,0)/r
        sharp = a+(c+beta*(su if beta>=0 else sl))/r
        need(0<sharp<=rate_hi,'selected rate upper enclosure')
        qmean = sum(p0*q[j] for p0,x,q in b['joint'])
        occ = sum(p0 for p0,x,q in b['joint'] if q[j]>0)
        for t,rate_upper in enumerate((rate_hi,sharp)):
            ell = transform(p['base_interarrival_laws'][j],eta/rate_upper,t==1)
            sv = transform(p['service_laws'][j],eta,t==1)
            need(0<ell<1 and 0<sv<1,'renewal transform domain')
            left[t] += b['h'][j]*occ*(1-sv)
            right[t] += b['h'][j]*(qmean+ell/(1-ell))
            if t==0:
                terms.append([pair(qmean),pair(ell),pair(sv)])
    div = r*b['delta']
    result = [(l/div,u/div) for l,u in zip(left,right)]
    need(result[0][0]<=result[1][0]<=result[1][1]<=result[0][1],'independent renewal tightening')
    return result,terms


def verified(pr,measure,proof,tol,evidence):
    measure['proof'] = proof
    return {'passed':True,'issues':[],'status':'verified','objective_sense':'minimize','bound_scope':'original_model','claim':pr['claim'],'value':pr['value'],'lower_bound':pr['lower_bound'],'upper_bound':pr['upper_bound'],'feasible':True,'lower_proved':True,'upper_proved':True,'objective_tolerance':out(tol,True),'evidence':evidence,'measurements':measure,'proof':proof}


def verify_renewal_probe(parameters,proposal):
    try:
        b = probe_base(parameters)
        budget(proposal)
        header(proposal,False)
        bands,terms = renewal_certificate(parameters,b)
        actions = [ids(maximal(b['cols'],q)) for mass,x,q in b['joint']]
        for js,(mass,x,q) in zip(actions,b['joint']):
            need(all(sum(j+1 in js for j in row)==int(any(q[j]>0 for j in row)) for row in b['rows']),'initial ancestor action')
        evidence = {'ancestor_rule':ANCESTOR,'transform_terms':terms,'initial_dispatches':actions,'cost_units':'supplied renewal parameters'}
        match(proposal['evidence'],evidence,'renewal certificate data')
        match(proposal['measurements'],{'model_scope':scope(),'native_calls':0,'statistical_sample_size':0},'renewal scope')
        err = check_band([proposal['lower_bound'],proposal['upper_bound']],bands[0],'renewal cost')
        need(number(proposal['value'])==number(proposal['upper_bound']),'renewal value interpretation')
        light = [j+1 for j,g in enumerate(b['cols']) if not g&b['heavy']]
        measure = {'scale':{'resources':b['n'],'buffers':b['m'],'system_index':b['r'],'role':'supplementary input'},'base_data':{'probability_space':'completed_uniform_product','heavy_resources':ids(sorted(b['heavy'])),'light_only_types':light,'printed_mixed_class':[],'rates':[list(map(pair,z)) for z in b['rates']],'moment_radius':pair(b['radius']),'service_rates':list(map(pair,b['mu'])),'holding_cost_range':list(map(pair,extent(b['h']))),'discount_rate':pair(b['delta'])},'witness':{'initial_atoms':[{'mass':pair(mass),'limit':list(map(pair,x)),'counts':q} for mass,x,q in b['joint']],'initial_actions':actions,'policy':ANCESTOR},'nondegeneracy':{'service_cv_squared':list(map(pair,b['scv'])),'interarrival_cv_squared':list(map(pair,b['acv'])),'incidence_ones':sum(len(g) for g in b['rows'])},'model_scope':scope(),'numeric_check':{'first_order':interval(bands[0]),'tighter_renewal_interval':interval(bands[1]),'rounding_error':out(err,True)}}
        proof = 'For independently selected H, an initially occupied buffer still holds a job if H precedes its first potential service completion. Dropping all departures bounds the population above by the initial count plus all arrivals. Discounting each renewal epoch sums a geometric series. The bounds use rational majorants of the arrival and service Laplace transforms. They hold for every admissible control. Maximal occupied laminar sets cover every backlogged resource and give a measurable preempt-resume FIFO policy for every joint initial atom. The width of the interval leaves the exact cost undetermined.'
        return verified(proposal,measure,proof,tolerance(bands[0][1]),evidence)
    except (KeyError,IndexError,TypeError,ValueError,ArithmeticError) as exc:
        return {'passed':False,'issues':[str(exc)]}


def edit(obj,path,value):
    if not path:
        return value
    key = path[0]
    new = obj.copy()
    new[key] = edit(obj[key],path[1:],value)
    return new


def without(obj,key):
    return {k:v for k,v in obj.items() if k!=key}


def denied(fn,*args):
    try:
        fn(*args)
    except (KeyError,IndexError,TypeError,ValueError,ArithmeticError):
        return 1
    raise ValueError('known-invalid mutation was accepted')


def domain_challenges(instance):
    # The host can submit these pure data mutations to the actual advance entry point.
    read_instance(instance)
    cases = [dict(instance=without(instance,k),history=[]) for k in ('instance_id','size','scale','construction','parameters')]
    for path,value in [(['construction','family'],'generic'),(['instance_id'],'unknown'),(['size'],'other'),(['scale'],True),(['parameters','resource_count'],33),(['parameters','system_index'],1000001),(['parameters','initial_queue_law','atoms'],[]),(['parameters','frozen_units','frozen_service_rate'],[0,1])]:
        cases.append(dict(instance=edit(instance,path,value),history=[]))
    cases.append(dict(instance=instance,history=[{'state':None,'requests':[],'results':[]}]))
    return cases


def check_domain_responses(instance,responses):
    try:
        cases = domain_challenges(instance)
        for case,ans in zip(cases,array(responses,len(cases),'one actual response per domain challenge')):
            budget(ans)
            match(ans['operation'],'finish','invalid benchmark cannot select an oracle')
            z = ans['result']
            match(z['status'],'unresolved','invalid benchmark reached a result branch')
            for key in ('claim','lower_bound','upper_bound','value'):
                match(z[key],None,'generic fallback issued a claim')
            match(z['objective_sense'],'minimize','invalid-input sense')
            match(z['bound_scope'],'original_model','invalid-input scope')
            need(type(z['evidence']['reason']) is str and bool(z['evidence']['reason']),'missing rejection reason')
        return {'passed':True,'issues':[],'rejections_checked':len(cases)}
    except (KeyError,IndexError,TypeError,ValueError,ArithmeticError) as exc:
        return {'passed':False,'issues':[str(exc)]}


def illustration():
    law = {'kind':'atoms','values':[0.5,1.5],'probabilities':[0.5,0.5]}
    x = [[0,0,0],[1,2,0]]
    a = [0.5,0.5,0.25]
    d = dict(REFS,service_rate=[[1,1]]*3,service_cv=[[1,4]]*3,interarrival_cv=[[1,4]]*3,arrival_limit=a,initial_limit=x,traffic_deviation_limit=[[0,1],'-infinity'],resource_load=[{'a':[1,1],'b':[0,1],'c':[0,1]},{'a':[3,4],'b':[0,1],'c':[0,1]}])
    return {'system_index':2,'resource_count':2,'job_type_count':3,'incidence':[[1,1,0],[1,0,1]],'holding_cost':[1,2,3],'discount_rate':1,'moment_radius':1,'service_laws':[law]*3,'base_interarrival_laws':[law]*3,'probability_space':{'kind':'completed_uniform_product'},'arrival_rate_family':[{'a':v,'b':0,'c':0} for v in a],'initial_queue_law':{'atoms':[{'probability':0.5,'limit':row,'offset':[0,0,0]} for row in x]},'derived':d}


def domain_tests():
    p = illustration()
    b = probe_base(p)
    z,_ = renewal_certificate(p,b)
    need(0<z[0][0]<z[0][1] and b['heavy']=={0} and b['joint'][1][2]==[2,4,0],'atomic illustration')
    mass,x,q = b['joint'][1]
    # One heavy equality, equal service means, and a strictly cheaper first type.
    target = [x[0]+x[1],F(0)]
    need(b['h'][0]<b['h'][1] and mass==F(1,2) and max(abs(a-v) for a,v in zip(target,x))==2,'positive-probability initial misalignment')
    near = edit(p,['arrival_rate_family',2],{'a':0.5,'b':-0.125,'c':0})
    near = edit(near,['derived','arrival_limit',2],0.5)
    near = edit(near,['derived','resource_load',1],{'a':[1,1],'b':[-1,8],'c':[0,1]})
    near = edit(near,['initial_queue_law','atoms',0,'offset',2],1)
    light = probe_base(near)
    need(light['heavy']=={0} and light['joint'][0][2][2]==1,'unit limiting load with light traffic')
    count = denied(probe_base,edit(near,['derived','traffic_deviation_limit',1],[0,1]))
    bad = edit(p,['initial_queue_law','atoms',1,'limit',2],0.25)
    count += denied(probe_base,edit(bad,['derived','initial_limit',1,2],0.25))
    count += denied(probe_base,edit(p,['derived','initial_limit'],list(reversed(p['derived']['initial_limit']))))
    count += denied(probe_base,edit(p,['derived','interarrival_cv',0],[1,2]))
    count += denied(probe_base,edit(p,['service_laws',0,'probabilities'],[0.5,0.25]))
    count += denied(probe_base,edit(p,['base_interarrival_laws',1,'values'],[0.5,2]))
    count += denied(rate_record,{'a':1,'b':-4,'c':3.5})
    count += denied(rate_record,{'a':1,'b':-4,'c':4})
    need(rate_record({'a':1,'b':-4,'c':4.125})[2]==F(33,8),'positive near-vertex rate')
    for mat in ([[1,1,0],[1,1,0]],[[1,0,1],[0,1,0]],[[1,0,1],[1,1,0],[0,1,1]]):
        count += denied(architecture,mat,len(mat),3)
    need(law_moments({'kind':'atoms','values':[1],'probabilities':[1]},F(100))==(1,0),'zero variance allowed')
    need(law_moments({'kind':'exponential','mean':1},F(1))==(1,1),'open MGF boundary')
    toy = dict(n=2,m=3,rows=[{0,1},{0,2}],cols=[{0,1},{0},{1}],spans=[(0,2),(0,1),(1,2)],kids=[[1,2],[],[]],h=[F(3,2),F(9,4),F(3)],lam=[F(7,8)]*3,q=[0,1,1])
    need(dispatch(toy,[0,0,1],None)==[2] and dispatch(toy,[1,0,1],None)==[0],'joint arrival forces preemption')
    count += denied(match,[2],dispatch(toy,[1,0,1],None),'missed preemption')
    count += denied(match,[0],dispatch(toy,[1,1,1],[1,0,0]),'excess parallel queues')
    arr = [[0,4,10],[0,6,12],[0,8,16]]
    srv = [[0,4,8],[0,2,5],[0,2,5]]
    th,L = new_review(toy,toy['q'])
    need(th==[1,0,0] and L==F(8,7),'controlled review length')
    early,_ = walk(toy,[arr,srv],True,1)
    match(early['events'][0],[[2,1],[2,3],[],[2,3],True],'wait through first innovation')
    count += denied(match,[pair(L),[2,3],[],[],True],early['events'][0],'premature timer')
    arr2 = [[0,F(1,2),10],arr[1],arr[2]]
    late,_ = walk(toy,[arr2,srv],True,2)
    match(late['events'][1],[pair(L),[2,3],[],[],True],'timer following first innovation')
    count += denied(match,False,late['events'][1][4],'missed timer review')
    tie,_ = walk(toy,[[[0,2,7],arr[1],arr[2]],srv],True,1)
    match(tie['events'][0][2:4],[[1],[2,3]],'simultaneous arrival and two FIFO completions')
    count += denied(match,[[],[2,3]],tie['events'][0][2:4],'incomplete simultaneous batch')
    return count


def history_check(history):
    match(history,[],'direct calculation expects empty batch history')


def mutations(inst,b,pr,enc,old,mis,paths):
    p,d = inst['parameters'],inst['parameters']['derived']
    count = denied(read_base,{'resources':b['n'],'jobs':[],'r':b['r']})
    for key in PRIMARY:
        count += denied(read_base,without(p,key))
        count += denied(read_base,edit(p,[key],False))
    for key in list(REFS)+list(VECTORS):
        flat = dict(p,derived=without(d,key))
        flat['derived.'+key] = d[key]
        count += denied(read_base,flat)
        count += denied(read_base,edit(p,['derived',key],False))
    for path,bad in [(['moment_radius'],1.01),(['incidence',0,0],True),(['derived','service_rate',0],[2,2]),(['derived','service_cv',0],[0,1]),(['derived','resource_load',0,'a'],[0,1]),(['derived','service_epochs','origin'],False),(['derived','arrival_count','epochs'],'derived.service_epochs'),(['derived','arrival_epochs','increments'],'base_interarrival_laws')]:
        count += denied(read_base,edit(p,path,bad))
    for case in domain_challenges(inst):
        if case['history']:
            count += denied(history_check,case['history'])
        else:
            count += denied(read_instance,case['instance'])
    count += denied(probe_base,p)
    for path,bad in [(['construction','initial_counts',0],False),(['construction','parent_type',0],0),(['construction','ranges','a',0],-1),(['construction','old_cost_per_new_cost'],[0,1]),(['construction','provenance'],'paper observations'),(['parameters','holding_cost',0],4),(['construction','all_present_alternatives'],[]),(['parameters','frozen_units','frozen_service_mean'],[9,1]),(['parameters','service_laws',0,'mean'],0.6666666666666666)]:
        count += denied(read_instance,edit(inst,path,bad))
    def audit(changed):
        return check_report(b,changed,enc,old,mis)
    for path,bad in [(['value'],pr['upper_bound']+1),(['lower_bound'],pr['lower_bound']+0.001),(['upper_bound'],pr['upper_bound']-0.001),(['claim'],'grid_optimum' if b['m']==1 else 'global_optimum'),(['bound_scope'],'selected_source_model'),(['evidence','frozen_killing_rate'],[-1,1]),(['evidence','initial_alignment_limit_sup_norm'],[-1,1]),(['evidence','expected_path_counts',0],[0,0]),(['evidence','dynamic_rule'],'static nonpreemptive rule'),(['evidence','ancestor_rule'],'use next arrival'),(['evidence','primary_units'],'frozen_predecessor')]:
        count += denied(audit,edit(pr,path,bad))
    l,u = enc['bands']['optimum']
    count += denied(check_band,[float(l)+0.0001,pr['upper_bound']],[l,u],'lower-bound direction')
    count += denied(check_band,[pr['lower_bound'],float(u)-0.0001],[l,u],'upper-bound direction')
    if b['k']!=1:
        previous_lo, previous_hi = pr['evidence']['frozen_intervals']['optimum']
        count += denied(audit, dict(pr, value=previous_hi, lower_bound=previous_lo, upper_bound=previous_hi))
        wrong = pr['evidence']['encoded_intervals']
        twice = {key:[float(number(v)*b['k']) for v in band] for key,band in pr['evidence']['frozen_intervals'].items()}
        for bands in (wrong,twice):
            fake = edit(pr,['evidence','frozen_intervals'],bands)
            a,z = bands['optimum']
            count += denied(audit,dict(fake,value=z,lower_bound=a,upper_bound=z))
    for key,truth in paths.items():
        raw = pr['evidence'][key]
        count += denied(match,{'certificate_file':'events.json'},truth,'inline path required')
        for path,bad in [(['events',0,0],[0,1]),(['events',0,1],[0]),(['events',0,2],[0]),(['events',0,3],[0]),(['events',0,4],not raw['events'][0][4]),(['events'],raw['events'][:-1]),(['final_effort',0],[-1,1]),(['final_idle',0],[-1,1])]:
            count += denied(match,edit(raw,path,bad),truth,'corrupt event witness')
    return count


def verify(instance,proposal,history):
    try:
        history_check(history)
        b = read_instance(instance)
        budget(proposal)
        header(proposal,b['m']==1)
        enc = certificates(b,F(1))
        old = certificates(b,b['k']) if b['k']!=1 else enc
        target,_,_ = split(b,totals(b,b['x']),b['h'],True)
        mis = max(abs(y-x) for y,x in zip(target,b['x']))
        error = check_report(b,proposal,enc,old,mis)
        clocks = fixture_clocks(b)
        paths,stats = {},{}
        for key,dynamic in [('ancestor_trace',False),('dynamic_trace',True)]:
            trace,witness = walk(b,clocks,dynamic,80)
            match(proposal['evidence'][key],trace,key)
            paths[key] = trace
            stats[key] = witness
        count = mutations(instance,b,proposal,enc,old,mis,paths)+domain_tests()
        one = b['m']==1
        choices = [1]*b['m']
        for j in reversed(range(b['m'])):
            if b['kids'][j]:
                a,c = b['kids'][j]
                choices[j] += choices[a]*choices[c]
        units = {'frozen':{key:interval(z) for key,z in old['bands'].items()},'encoded':{key:interval(z) for key,z in enc['bands'].items()}}
        measure = {'scale':{'id':b['name'],'tier':instance['size'],'resources':b['n'],'buffer_and_control_count':b['m'],'system_index':b['r'],'time_domain':'continuous infinite horizon','roster_coverage':'one inspected input'},'base_data':{'provenance':ORIGIN,'clock_factor':pair(b['k']),'service_mean_frozen':pair(1/b['old_mu']),'discount_frozen':pair(b['delta']/b['k']),'moment_radius_encoded':pair(b['radius']),'encoded_data_ranges':{key:list(map(pair,z)) for key,z in b['ranges'].items()},'arrival_rate_at_r_frozen':[pair(z/b['k']) for z in b['lam']],'loads_at_r':[pair(a+c/b['r']) for a,bb,c in b['loads']],'heavy_resources':ids(sorted(b['heavy'])),'joint_initial_atom_count':len(b['joint'])},'witness':{'rule_ancestor':ANCESTOR,'rule_dynamic':DYNAMIC,'initial_counts':b['q'],'initial_dispatch':ids(maximal(b['cols'],b['q'])),'seed':b['seed'],'coordinate_rule':COORD,'replayed':stats},'nondegeneracy':{'incidence_ones':sum(map(len,b['rows'])),'all_present_feasible_binary_actions':choices[0],'all_present_examples':instance['construction']['all_present_alternatives'],'positive_variance_streams':2*b['m'],'forced_single_buffer':one},'model_scope':scope(),'numeric_check':{'primary_units':'instance_parameters','independent_intervals':units,'frozen_killing_rate':pair(old['eta']),'encoded_killing_rate':pair(enc['eta']),'positive_part_lower_frozen':out(old['free'],False),'dynamic_minimum_workload_dual':list(map(pair,old['dual'])),'alignment_error_limit':pair(mis),'scaled_initial_second_moment_bound':pair(max(b['x'])**2),'maximum_reporting_discrepancy':out(error,True),'regressions_rejected':count,'statistical_sample_size':0}}
        measure['model_scope'].update(objective='Sum over all types of h_j E[integral exp(-delta*t) Q_j(r^2*t)/r dt].',comparison_class='Full-F measurable Definition 2 competitors, including advance information and divisible effort.',witness_information='Current queues and review state, FIFO service with preemption and resumption.')
        proof = 'Changing physical time to independent exponential observation gives E[h·Q(H)]/(rδ). T_j(u)≤u holds for every admissible path, so the free positive part at H proves the lower estimate without a causality assumption. Under ancestor priority the chain through a node receives exactly one common-rate service when occupied. Its killed population minus the parent-chain population gives the attainable class mean. The disjoint chosen types cover every backlogged heavy resource. Integration of their indicators gives continuous nondecreasing allocations and idle times. Positive nonexplosive renewal streams and a primitive event in every review extend the rules to the infinite horizon almost surely. For the separate dynamic-policy interval, causal dispatch and exponential memorylessness give the resource marginal means. Primal and dual workload calculations bound the cost at those means. Positive singleton costs permit increasing individual resource totals in the upper calculation. The witnesses need no independence between resource workloads. The primary result evaluates the clock in the instance parameters.'
        if one:
            proof += ' With a single heavy FIFO buffer, (4c) fixes unit effort on existing jobs and the server idles when empty. The resulting common queue path gives the optimum 2*(sqrt(19)-2)/3.'
        else:
            proof += ' The upper endpoint bounds the finite-system minimum. A finite-r multiclass optimizer remains undetermined. The workload LP and the conditional asymptotic policy result do not close that gap.'
        evidence = {'ancestor_rule':ANCESTOR,'dynamic_rule':DYNAMIC,'instance_cost_certificates':units['encoded'],'frozen_cost_certificates':units['frozen'],'cost_per_encoded_cost':pair(b['k']),'value_scope':proposal['evidence']['value_scope']}
        return verified(proposal,measure,proof,tolerance(enc['bands']['optimum'][1]),evidence)
    except (KeyError,IndexError,TypeError,ValueError,ArithmeticError) as exc:
        return {'passed':False,'issues':[str(exc)]}


def roster(records):
    array(records,10,'expected ten submitted records')
    seen,dims,converted = set(),set(),set()
    counts = {'small':0,'medium':0,'large':0}
    for rec in records:
        fields(rec,['instance','proposal','history'],'suite record')
        b = read_instance(rec['instance'])
        name = b['name']
        dimension = (b['n'],b['m'],b['r'])
        need(name not in seen and dimension not in dims,'duplicate ID or relabelled mathematical data')
        dims.add(dimension)
        seen.add(name)
        counts[rec['instance']['size']] += 1
        if b['k']!=1:
            converted.add(name)
    need(seen==set(ROSTER) and counts=={'small':3,'medium':4,'large':3},'tier roster')
    expected = {s+'_'+v for s in counts for v in ('02','03')}
    need(len(converted)==6 and converted==expected,'six converted inputs across three strata')
    return counts,sorted(converted),[list(z) for z in sorted(dims)]


def verify_suite(records):
    try:
        counts,converted,dims = roster(records)
        tests = denied(roster,records[:-1])+denied(roster,records[:-1]+[records[0]])
        results = {}
        for rec in records:
            name = rec['instance']['instance_id']
            ans = verify(rec['instance'],rec['proposal'],rec['history'])
            need(ans['passed'],name+' '+str(ans['issues']))
            results[name] = {'claim':ans['claim'],'instance_interval':[ans['lower_bound'],ans['upper_bound']]}
        return {'passed':True,'issues':[],'tier_counts':counts,'converted_ids':converted,'dimensions_I_J_r':dims,'results':results,'roster_regressions':tests}
    except (KeyError,IndexError,TypeError,ValueError,ArithmeticError) as exc:
        return {'passed':False,'issues':[str(exc)]}


def source_forms():
    # Assemble historical spellings so that the diagnostic does not match its own implementation.
    return ('.'+'_'*2+'floor'+'_'*2,'.read'+'_bytes(','.write'+'_text(','from '+'path'+'lib import','import '+'path'+'lib','import '+'gurobi'+'py','from '+'gurobi'+'py import','from '+'hash'+'lib import')


def source_pair(sources,pins):
    fields(sources,['algorithm','checker'],'two complete submitted programs required',True)
    fields(pins,['algorithm','checker'],'two independently authenticated source digests required',True)
    actual = {}
    for role in ('algorithm','checker'):
        src = sources[role]
        need(type(src) is str and 0<len(src)<=400000,'source-text budget')
        digest = hashlib.sha256(src.encode('utf-8')).hexdigest()
        match(pins[role],digest,'raw source digest '+role)
        normalized = ' '.join(src.split())
        need(all(token not in normalized for token in source_forms()),'historical source regression in '+role)
        actual[role] = digest
    return actual


def source_regression(sources,authenticated_sha256):
    try:
        hashes = source_pair(sources,authenticated_sha256)
        rejected = 0
        # Fresh digests isolate the source-form checks from identity failures.
        forms = source_forms()
        additions = ['x'+forms[0]+'()', 'x'+forms[1]+')','x'+forms[2]+'s)',forms[3]+' Path',forms[4],forms[5],forms[6]+' Model',forms[7]+' sha256']
        for role in ('algorithm','checker'):
            rejected += denied(source_pair,sources,dict(authenticated_sha256,**{role:'invalid'}))
            for line in additions:
                changed = dict(sources)
                changed[role] = line+'\n'+sources[role]
                pins = dict(authenticated_sha256)
                pins[role] = hashlib.sha256(changed[role].encode('utf-8')).hexdigest()
                need(len(changed[role])<=400000,'insufficient source budget for full-program regression')
                rejected += denied(source_pair,changed,pins)
        return {'passed':True,'issues':[],'checked_raw_sha256':hashes,'rejected_source_mutations':rejected,'coverage':'Authenticated text and specified historical spellings. Host parsing and general dependency validation are separate.'}
    except (KeyError,TypeError,ValueError,UnicodeError) as exc:
        return {'passed':False,'issues':[str(exc)]}


def verify_package(records,sources,authenticated_sha256):
    binding = source_regression(sources,authenticated_sha256)
    if not binding['passed']:
        return binding
    result = verify_suite(records)
    if result['passed']:
        result['source_regression'] = binding
    return result

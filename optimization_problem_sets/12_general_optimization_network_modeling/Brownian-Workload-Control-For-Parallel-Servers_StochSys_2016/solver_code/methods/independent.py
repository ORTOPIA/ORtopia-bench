from fractions import Fraction as F
from math import ceil, floor

MODEL = '2728aee23d137d456b795fd0d742d54477e02b522b39a9748b620c3656afdc25'
# Widths in source order, then (workloads, buffers, servers, activities, external).
CAT = {
    'small_01': ('2',(1,2,2,3,0)), 'small_02': ('21',(2,3,3,5,1)), 'small_03': ('12',(2,3,3,6,2)),
    'medium_01': ('221',(3,5,5,9,2)), 'medium_02': ('122',(3,5,5,10,3)),
    'medium_03': ('2121',(4,6,6,11,3)), 'medium_04': ('1212',(4,6,6,12,4)),
    'large_01': ('22121',(5,8,8,16,5)), 'large_02': ('212121',(6,9,9,17,5)), 'large_03': ('21212121',(8,12,12,24,8))}
GROUPS = ('network','primitives','cost','workload','derived','selection')
OPEN = ('i','i.parameters','i.parameters.network','i.parameters.primitives','i.parameters.cost','i.parameters.workload','i.parameters.derived','i.parameters.selection','i.construction','i.construction.witness','i.construction.actual_ranges')
PAGES = (11,14,16,17,18,19,20,21,22,23,24,26,27,32,33,34,36,37,38,41,42,43,44,45,46,47,48,49,50,54)
ORIGIN = 'Frozen experimental base network and numerical coefficients from the supplied predecessor generator. The Section 9 illustration supplies the small_02 topology. The supplied source defines the equations.'
MODEL_TEXT = 'Pesic–Williams Section 7 REWF. Definitions 4.7–4.8 and (7.2): inf over supporting Brownian spaces and adapted cadlag nondecreasing U, U(0)>=0, of E integral_0^infinity exp(-gamma*t) kappa.W(t) dt, with W=xi+reduced_G U>=0 at all times and xi Brownian from zero with drift M theta and covariance M Sigma M transpose. Definition 7.2 fixes the columns.'
RELATION = 'The Brownian law uses limiting rates and variances. Equations (2.16)-(2.17) and (3.12)-(3.13) use actual service allocations, renewal counts and scaled queues at finite r. The source gives no finite-r cost-preserving lift or finite-r numerical bound. General threshold-policy asymptotic optimality is Conjecture 8.1.'
LEAST = 'Start the path iterates Y^0=0. On the observed prefix [0,t] take Y_i^(n+1)(t)=sup_{0<=s<=t} max(0,(P Y^n(s))_i-xi_i(s)). Set U_i*(t)=lim_n Y_i^n(t)/diagonal_i and W*=xi+reduced_G U*. In Case II dependencies can be evaluated from their leaves. In Case I take the unique fixed point. At zero U*=0. Reflection occurs only on the corresponding zero face.'
UPPER = 'On the designated filtered Brownian space observe xi through the present t. Maintain A_i(t)=max(0,sup_{0<=s<=t}(-xi_i(s))). Apply U(t)=gain A(t), W(t)=xi(t)+A(t). Start at zero. Coordinate minima include every intervening time. Use the current vector of extrema for all simultaneous changes.'
LIFT = 'Place each reduced coordinate only at its specified one-based full position and set all other full coordinates to zero.'
INFO = 'Future increments are independent of the present filtration. Both policies use only the observed prefix. An independent exponential integration time is used only in the expectation identity.'
PRECISION = 'Rational brackets for each positive quadratic root. Objective endpoints rounded outward to multiples of 2^-42.'
PROOF = 'The global primal and dual attain load one. Strict slack eliminates every nonbasic variable. Positive server prices force saturation, and leaf balances uniquely fix the remaining variables. Within each tight unit-rate tree all local dual coordinates agree and server normalization fixes their value. The fiber selection attains h*q=kappa*w at every w. The checked nonnegative full and reduced maps preserve workloads on the same filtered space. On every compact prefix, the running-supremum map in (7.9) contracts in the sum of kappa-weighted coordinate sup norms with factor max_j (kappa P)_j/kappa_j. Its iterates from zero are continuous and adapted. Any admissible normalized control dominates all iterates by monotonicity and feasibility, including when it has an initial jump. Thus the fixed point is least. Positive kappa H gives minimum pathwise holding cost and the resulting law is the same across supporting spaces. For every admissible Y, Y_i(s)>=-xi_i(s)+(P Y(s))_i, hence Y_i(t)>=A_i(t) at each t. The nonnegative gain applied to A gives W=xi+A simultaneously for all t. Both rules use only the observed Brownian prefix and the original filtration. Tonelli at an independent Exp(gamma) time T gives J=E[kappa W(T)]/gamma. The scalar discounted hitting probability for level -x is exp(-x*(d+sqrt(d*d+2*gamma*v))/v), obtained from (v/2)f_second+d*f_first=gamma*f with unit boundary value at -x and decay at positive infinity. Integration gives the positive mean-deficit root of gamma*a*a+d*a=v/2. E[xi(T)]=d/gamma. These identities give the lower expression and the exact cost of the feasible upper policy. Scalar reflection attains both. In coupled cases the least-policy objective remains inside the reported interval.'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def match(actual, ref, path):
    # A Fraction in a reference denotes a JSON number. An int denotes a required JSON integer.
    if type(ref) is dict:
        need(type(actual) is dict, path+' requires an object')
        if path not in OPEN:
            need(len(actual)==len(ref), path+' incorrect members')
        for key,val in ref.items():
            need(key in actual, path+'.'+key+' missing')
            match(actual[key], val, path+'.'+key)
    elif type(ref) is list:
        need(type(actual) is list and len(actual)==len(ref), path+' array dimensions')
        for i,val in enumerate(ref):
            match(actual[i], val, path+'['+str(i)+']')
    elif type(ref) is F:
        need(type(actual) in (int,float) and actual==ref, path+' incorrect numerical value')
    else:
        need(type(actual) is type(ref) and actual==ref, path+' incorrect typed value')


def wire(obj):
    if type(obj) is F:
        return obj.numerator if obj.denominator==1 else float(obj)
    if type(obj) in (list,tuple):
        return [wire(v) for v in obj]
    if type(obj) is dict:
        return {k:wire(v) for k,v in obj.items()}
    return obj


def pair(v):
    z = F(v)
    return [z.numerator,z.denominator]


def pairs(a):
    return [[pair(v) for v in row] for row in a]


def dot(a,b):
    need(len(a)==len(b),'inner product dimensions')
    return sum((u*v for u,v in zip(a,b)),F(0))


def transpose(a):
    return [list(col) for col in zip(*a)]


def mv(a,v):
    return [dot(row,v) for row in a]


def product(a,b):
    cols = transpose(b)
    return [[dot(row,col) for col in cols] for row in a]


def diagonal(v):
    return [[z if i==j else F(0) for j in range(len(v))] for i,z in enumerate(v)]


def rank(a):
    rows = [[F(t) for t in row] for row in a]
    r = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(r,len(rows)) if rows[i][col]),None)
        if pivot is None:
            continue
        rows[r],rows[pivot] = rows[pivot],rows[r]
        for i in range(r+1,len(rows)):
            if rows[i][col]:
                factor = rows[i][col]/rows[r][col]
                rows[i] = [v-factor*u for v,u in zip(rows[i],rows[r])]
        r += 1
    return r


def base_reference(ident):
    need(type(ident) is str and len(ident)<=9 and ident in CAT,'unknown frozen ID')
    layout,(l,ni,nk,nj,ne) = CAT[ident]
    widths = [int(ch) for ch in layout]
    tier,serial = ident.split('_')
    variant = int(serial)
    need(len(widths)==l and sum(widths)==ni==nk and max(ni,nk)<=nj<=ni*nk,'frozen dimensions')
    heads,edges,arrival = [],[],[]
    for width in widths:
        i = len(arrival)+1
        heads.append(i)
        edges.append((i,i))
        if width==2:
            edges.extend([(i,i+1),(i+1,i+1)])
            arrival.extend([F(3,2),F(1,2)])
        else:
            need(width==1,'frozen tree width')
            arrival.append(F(1))
    service = [F(1)]*len(edges)
    for consumer in range(0 if ne==l else 1,l):
        processor = (consumer-1)%l
        edges.append((heads[consumer],heads[processor]))
        service.append(F(2+(variant+processor)%3,8))
    need(len(edges)==nj,'frozen activity count')
    net = {'buffer_count':ni,'server_count':nk,'activity_count':nj,'server_ones':[1]*nk,
           'activity_buffer':{str(j):i for j,(i,k) in enumerate(edges,1)},'activity_server':{str(j):k for j,(i,k) in enumerate(edges,1)}}
    rates = {'arrival_limit':arrival,'service_limit':service,'arrival_offset':[F((i+2*variant)%7-3,32) for i in range(ni)],'service_offset':[F(0)]*nj}
    times = {'arrival_second_moment':[F(13+(i+variant)%5,8) for i in range(ni)],'service_second_moment':[F(12+(j+2*variant)%8,8) for j in range(nj)]}
    p = {'network':net,'primitives':{'rate_sequence':rates,'standardized_times':times},'cost':{'discount_rate':F(4+variant,8),'class_holding_rates':[F(8+(i+variant)%4,8) for i in range(ni)]},
         'workload':{'row_scales':[F(w) for w in widths]},'derived':{},'selection':{}}
    return {'instance_id':ident,'size':tier,'scale':{'workload':l,'buffers':ni,'servers':nk,'activities':nj},'parameters':p}


def components(n,edges):
    adj = [[] for _ in range(n)]
    for u,v in edges:
        need(0<=u<n and 0<=v<n and u!=v,'invalid graph edge')
        adj[u].append(v)
        adj[v].append(u)
    labels = [-1]*n
    count = 0
    for root in range(n):
        if labels[root]>=0:
            continue
        labels[root] = count
        queue = [root]
        for u in queue:
            for v in adj[u]:
                if labels[v]<0:
                    labels[v] = count
                    queue.append(v)
        count += 1
    return labels,count


def external_case(l,links):
    need(components(l,links)[1]==1,'disconnected extended graph')
    processed = sorted(k for i,k in links)
    if processed==list(range(l)):
        return 'I'
    need(processed==list(range(l-1)),'external processing degree or root numbering')
    return 'II'


def allocation(buf,srv,lam,mu,nk):
    price = F(1,nk)
    slack = [price*(1-v) for v in mu]
    need(min(slack)>=0 and price*sum(lam)==1 and nk*price==1,'global dual feasibility or objective')
    pending = [j for j,z in enumerate(slack) if z==0]
    demand,capacity = list(lam),[F(1)]*nk
    x = [F(0)]*len(mu)
    for _ in range(len(pending)):
        for j in pending:
            i,k = buf[j],srv[j]
            if sum(buf[t]==i for t in pending)==1:
                share = demand[i]/mu[j]
            elif sum(srv[t]==k for t in pending)==1:
                share = capacity[k]
            else:
                continue
            need(share>0,'nonpositive basic share')
            x[j] = share
            demand[i] -= mu[j]*share
            capacity[k] -= share
            pending.remove(j)
            break
        else:
            raise ValueError('tight columns do not admit unique leaf elimination')
    need(not pending and not any(demand+capacity),'inconsistent leaf balances')
    return x,slack


def renewal(m2):
    v = m2-1
    need(v>=0,'invalid second moment')
    atoms = [F(1,2),1+2*v]
    prob = [4*v/(1+4*v),1/(1+4*v)]
    need(min(atoms)>0 and min(prob)>=0 and sum(prob)==1 and dot(atoms,prob)==1 and dot([s*s for s in atoms],prob)==m2,'indexed renewal moments')
    return v


def covariance_domain(class_var,work_var):
    return {'class_positive_definite':min(class_var)>0,'workload_positive_definite':min(work_var)>0}


def ids(values,n,limit):
    need(type(values) is list and len(values)==n and all(type(v) is int and 1<=v<=limit for v in values),'one-based selection required')
    return list(values)


def bind_instance(inst,ref):
    match(inst,ref,'i')
    sel = inst['parameters']['selection']
    need(('retained_idle_server' in sel)==('retained_idle_server' in ref['parameters']['selection']),'conditional retained idle position')


def reconstruct(inst):
    need(type(inst) is dict,'instance object required')
    ref = base_reference(inst['instance_id'])
    match(inst,ref,'i')
    p = inst['parameters']
    net,prim = p['network'],p['primitives']
    ni,nk,nj = net['buffer_count'],net['server_count'],net['activity_count']
    l = ref['scale']['workload']
    buf = [net['activity_buffer'][str(j)]-1 for j in range(1,nj+1)]
    srv = [net['activity_server'][str(j)]-1 for j in range(1,nj+1)]
    need(len(set(zip(buf,srv)))==nj and set(buf)==set(range(ni)) and set(srv)==set(range(nk)),'endpoint coverage')
    rate = {key:[F(v) for v in prim['rate_sequence'][key]] for key in ('arrival_limit','arrival_offset','service_limit','service_offset')}
    times = {key:[F(v) for v in prim['standardized_times'][key]] for key in ('arrival_second_moment','service_second_moment')}
    lam,mu = rate['arrival_limit'],rate['service_limit']
    ao,so = rate['arrival_offset'],rate['service_offset']
    av = [renewal(v) for v in times['arrival_second_moment']]
    sv = [renewal(v) for v in times['service_second_moment']]
    gamma = F(p['cost']['discount_rate'])
    h = [F(v) for v in p['cost']['class_holding_rates']]
    c = [F(v) for v in p['workload']['row_scales']]
    need(min(lam+mu+c+h+[gamma])>0,'positive coefficient required')
    C = [[int(z==i) for z in buf] for i in range(ni)]
    A = [[int(z==k) for z in srv] for k in range(nk)]
    R = [[v*m for v,m in zip(row,mu)] for row in C]
    x,slack = allocation(buf,srv,lam,mu,nk)
    need(mv(R,x)==lam and mv(A,x)==net['server_ones'],'nominal balance and saturation')
    basic = [j for j,v in enumerate(x) if v>0]
    bn = len(basic)
    nb = list(range(bn,nj))
    need(basic==list(range(bn)) and buf[:bn]==sorted(buf[:bn]) and all(slack[j]>0 for j in nb),'basic order or strict slack')
    edges = [(i,ni+k) for i,k in zip(buf,srv)]
    labels,num = components(ni+nk,[edges[j] for j in basic])
    bt,st = labels[:ni],labels[ni:]
    need(num==l==ni+nk-bn and bt==sorted(bt) and st==sorted(st),'basic forest or tree order')
    groups = [(bt[buf[j]],st[srv[j]]) for j in nb]
    need(groups==sorted(groups),'nonbasic source order')
    ext = [j for j in nb if bt[buf[j]]!=st[srv[j]]]
    case = external_case(l,[(bt[buf[j]],st[srv[j]]) for j in ext])
    need(len(ext)==CAT[inst['instance_id']][1][4] and components(ni+nk,[edges[j] for j in basic+ext])[1]==1,'extended network census')
    cross = [[groups.count((i,k)) for k in range(l)] for i in range(l)]
    K = A+[[-int(j==t) for j in range(nj)] for t in nb]
    pn = nk+len(nb)
    rk = rank(K)
    reversible = rank(K+R)-rk
    need(rk==pn and reversible==ni-l,'control or reversible rank')
    blocks = {'H':[r[:bn] for r in R],'J':[r[bn:] for r in R],'B':[r[:bn] for r in A],'N':[r[bn:] for r in A],'K':K}
    r0 = 1+max(abs(v)/m for v,m in zip(ao+so,lam+mu))
    rate_floor = min(m-abs(v)/r0 for v,m in zip(ao+so,lam+mu))
    need(rate_floor>0,'rate positivity for all r')
    theta = [v-s for v,s in zip(ao,mv(C,[u*t for u,t in zip(so,x)]))]
    for r in (r0,r0+5):
        arrivals = [m+v/r for m,v in zip(lam,ao)]
        served = mv(C,[(m+v/r)*t for m,v,t in zip(mu,so,x)])
        need([r*(a-s) for a,s in zip(arrivals,served)]==theta,'rate sequence drift')
    sigma = [lam[i]*av[i]+sum(R[i][j]*sv[j]*x[j] for j in range(nj)) for i in range(ni)]
    Sigma = diagonal(sigma)
    cheap = ids(p['derived']['minimizing_buffer'],l,ni)
    servers = ids(p['selection']['basic_servers'],l,nk)
    local,duals,M,Pi,kappa,pos = [],[],[],[],[],[]
    for e in range(l):
        ib = [i for i in range(ni) if bt[i]==e]
        ks = [k for k in range(nk) if st[k]==e]
        js = [j for j in basic if bt[buf[j]]==e]
        inside = [j for j in nb if bt[buf[j]]==st[srv[j]]==e]
        need(len(js)==len(ib)+len(ks)-1 and sum(row[e] for row in cross)<=len(inside)+1,'local tree or processing count')
        cols = js+inside
        lr = [[R[i][j] for j in cols] for i in ib]
        la = [[A[k][j] for j in cols] for k in ks]
        lx = [x[j] for j in cols]
        demands = [lam[i] for i in ib]
        need(mv(lr,lx)==demands and mv(la,lx)==[1]*len(ks),'local primal feasibility')
        need(rank([row[:len(js)] for row in lr+la])==len(js),'local basic rank')
        local.append({'buffers':[i+1 for i in ib],'servers':[k+1 for k in ks],'basic':[j+1 for j in js],'internal':[j+1 for j in inside],'R':lr,'A':la,'allocation':lx})
        # Tight unit-rate edges equate the two endpoint prices on the entire connected tree.
        unit = F(1,len(ks))
        y,z = [unit]*len(ib),[unit]*len(ks)
        need(sum(z)==dot(y,demands)==1,'local dual normalization or objective')
        for j in cols:
            margin = z[ks.index(srv[j])]-mu[j]*y[ib.index(buf[j])]
            need((margin==0 if j in js else margin>0),'local complementary slackness')
        duals.append({'y':y,'z':z})
        row = [c[e]*unit if bt[i]==e else F(0) for i in range(ni)]
        M.append(row)
        Pi.append([c[e]*unit if st[k]==e else F(0) for k in range(nk)])
        kmin = min(h[i]/row[i] for i in ib)
        i = cheap[e]-1
        need(i in ib and h[i]==row[i]*kmin,'selected buffer fails exact fiber minimum')
        need(any(buf[j]==i and srv[j]+1==servers[e] for j in js),'ineligible basic server')
        kappa.append(kmin)
        ap = [j for j in ext if st[srv[j]]==e]
        pos.append(nk+1+ap[0]-bn if ap else servers[e])
    selection = {'basic_servers':servers}
    if case=='II':
        selection['retained_idle_server'] = servers[-1]
    I = diagonal([F(1)]*l)
    phi = [[1/M[e][i] if i+1==cheap[e] else F(0) for e in range(l)] for i in range(ni)]
    need(product(M,phi)==I and [dot(h,col) for col in transpose(phi)]==kappa and rank(M)==l,'workload fiber or row space')
    G = [Pi[e]+[Pi[e][srv[j]]-mu[j]*M[e][buf[j]] for j in nb] for e in range(l)]
    need(product(M,R)==product(G,K),'MR differs from GK')
    need(len(set(pos))==l and all(1<=v<=pn for v in pos),'retained full positions')
    lift = [[int(j==v) for v in pos] for j in range(1,pn+1)]
    g = product(G,lift)
    col_cost = [dot(kappa,col) for col in transpose(g)]
    for j,col in enumerate(transpose(g)):
        need(col[j]>0 and all(a<=0 for i,a in enumerate(col) if i!=j) and sum(a<0 for a in col)<=1,'retained column signs')
    drift = mv(M,theta)
    V = product(product(M,Sigma),transpose(M))
    var = [V[i][i] for i in range(l)]
    gates = covariance_domain(sigma,var)
    need(V==diagonal(var) and all(gates.values()),'class or workload covariance outside frozen domain')
    counts = {'basic':bn,'nonbasic':len(nb),'full_controls':pn,'workload':l,'reduced_controls':l,'external':len(ext)}
    derived = {'C':C,'A':A,'lambda':lam,'mu':mu,'R':R,'squared_cv':{'arrival':av,'service':sv},'nominal_allocation':{'load':F(1),'allocation':x},
               'theta':theta,'Sigma':Sigma,'counts':counts,'partitioned_matrices':blocks,'local_programs':local,'local_duals':duals,'M':M,'Pi':Pi,'G':G,
               'kappa':kappa,'minimizing_buffer':cheap,'reduced_G':g,'workload_brownian_law':{'initial':[F(0)]*l,'drift':drift,'covariance_rate':V}}
    arrays = dict(rate)
    arrays.update(times)
    arrays.update({'discount_rate':[gamma],'holding':h,'row_scales':c,'basic_shares':[x[j] for j in basic],'class_variance':sigma,'workload_variance':var,'theta':theta,'kappa':kappa,'column_cost':col_cost})
    ranges = {key:[min(values),max(values)] for key,values in arrays.items()}
    need(min(col_cost)>=F(5,16) and ranges['basic_shares'][0]>=F(1,2) and all(F(1,4)<=mu[j]<=F(1,2) for j in ext),'frozen parameter margins')
    witness = {'allocation':x,'class_dual_numerators':[1]*ni,'server_dual_numerators':[1]*nk,'dual_denominator':nk,'retained_full_positions':pos}
    ref['parameters'].update({'derived':derived,'selection':selection})
    ref['construction'] = {'provenance':ORIGIN,'witness':witness,'actual_ranges':ranges}
    bind_instance(inst,ref)
    return ref,{'slack':slack,'case':case,'cross':cross,'r0':r0,'rate_floor':rate_floor,'gates':gates,'var':var,'rank_K':rk,'reversible':reversible,'phi':phi,'lift':lift}


def control_matrices(g,G,kappa):
    n = len(g)
    eye = diagonal([F(1)]*n)
    beta = [g[j][j] for j in range(n)]
    H = [[v/beta[j] for j,v in enumerate(row)] for row in g]
    P = [[z-v for z,v in zip(ir,hr)] for ir,hr in zip(eye,H)]
    b = [dot(kappa,col) for col in transpose(H)]
    q = max(dot(kappa,col)/kappa[j] for j,col in enumerate(transpose(P)))
    need(min(v for row in P for v in row)>=0 and min(b)>0 and 0<=q<1,'prefix contraction or column cost')
    # Walk the frozen chain or ring one turn. Sum the geometric tail exactly.
    power = eye
    total = [[F(0)]*n for _ in range(n)]
    for _ in range(n):
        total = [[x+y for x,y in zip(row,term)] for row,term in zip(total,power)]
        power = product(P,power)
    turn = power[0][0]
    need(0<=turn<1 and power==diagonal([turn]*n),'chain or ring propagation')
    gain = [[v/(beta[i]*(1-turn)) for v in row] for i,row in enumerate(total)]
    cone = product(gain,G)
    need(all(v>=0 for row in gain+cone for v in row) and product(g,gain)==eye and product(g,cone)==G,'cone and feasible-control witnesses')
    return beta,H,P,b,q,gain,cone


def upper_trace(vertices,g,gain):
    running = [F(0)]*len(g)
    last = list(running)
    trace = []
    for xi in vertices:
        running = [max(a,-s) for a,s in zip(running,xi)]
        u = mv(gain,running)
        w = [s+t for s,t in zip(xi,mv(g,u))]
        need(min(w)>=0 and all(v>=old for v,old in zip(u,last)) and w==[s+a for s,a in zip(xi,running)],'causal upper control state')
        trace.append((running,u,w))
        last = u
    return trace


def path_tests(g,beta,H,P,gain,kappa):
    n = len(g)
    j = next((t for t in range(n) if any(row[t]>0 for row in P)),0)
    zero = [F(0)]*n
    face = [F(2*int(i!=j)) for i in range(n)]
    push = [F(int(i==j)) for i in range(n)]
    final = [u+v for u,v in zip(face,push)]
    states = [(zero,zero),(face,zero),(face,push),(final,push)]
    xi = [[w_i-s for w_i,s in zip(w,mv(H,y))] for w,y in states]
    trace = upper_trace(xi,g,gain)
    running = list(zero)
    for (w,y),s,(_,u,wu) in zip(states,xi,trace):
        running = [max(a,py-t) for a,py,t in zip(running,mv(P,y),s)]
        need(running==y and min(w)>=0 and all(t<=b*v for t,b,v in zip(y,beta,u)) and dot(kappa,w)<=dot(kappa,wu),'least fixed point or policy ordering')
    # All driving expressions are affine per segment. On the push segment W_j is identically zero.
    gap = dot(kappa,trace[-1][2])-dot(kappa,final)
    need(xi[0][j]==xi[-1][j]==0 and trace[-1][0][j]==1,'lost an interior minimum')
    need((gap>0 if n>1 else gap==0),'face test did not distinguish coupled policies')
    for suffix in ([F(-4)]*n,[F(3)]*n):
        need(upper_trace(xi+[suffix],g,gain)[:-1]==trace,'future increment changed an earlier action')
    dip = [-F(i+1) for i in range(n)]
    simultaneous = upper_trace([zero,dip,zero],g,gain)
    need(simultaneous[1][2]==zero and simultaneous[-1][0]==[-s for s in dip],'simultaneous reflection or recovery')
    return {'interior_deficit':trace[-1][0],'least_final_workload':final,'upper_final_workload':trace[-1][2],'holding_cost_difference':gap,'simultaneous_deficit':simultaneous[-1][0],'statistical_weight':0}


def root_interval(d,v,gamma):
    # Binary search on integer numerators. Every residual is an exact rational comparison.
    scale = 2**124
    lo,hi = 0,16*scale
    def sign(k):
        return 2*gamma*k*k+2*d*k*scale-v*scale*scale
    need(sign(lo)<0<sign(hi),'frozen positive-root bracket')
    for _ in range(128):
        mid = (lo+hi)//2
        s = sign(mid)
        if s==0:
            return F(mid,scale),F(mid,scale)
        if s<0:
            lo = mid
        else:
            hi = mid
    need(hi-lo==1 and sign(lo)<0<sign(hi),'root precision')
    return F(lo,scale),F(hi,scale)


def deficit_wire(d,v,gamma,lo,hi):
    # Recover the producer's 72-bit square-root representation from an independently bracketed deficit.
    scale = 2**72
    disc = d*d+2*gamma*v
    index = floor((2*gamma*lo+d)*scale)
    if F(index+1,scale)**2<=disc:
        index += 1
    left = F(index,scale)
    right = left+F(1,scale)
    need(0<=left and left*left<=disc<right*right,'radical wire grid')
    if left*left==disc:
        right = left
    a,z = (left-d)/(2*gamma),(right-d)/(2*gamma)
    need(0<=a<=z and max(lo,a)<=min(hi,z) and gamma*a*a+d*a<=v/2<=gamma*z*z+d*z,'root enclosure disagreement')
    return a,z


def outward(z,up):
    scale = 2**42
    index = ceil(z*scale) if up else floor(z*scale)
    need(abs(index)<2**53,'endpoint representation')
    return F(index,scale)


def scope():
    return {'selected_model_id':MODEL,'selected_model':MODEL_TEXT,'source_pages':list(PAGES),'full_selected_domain':True,'relation_to_physical_system':RELATION}


def objective(ref,c):
    p = ref['parameters']
    d = p['derived']
    g,G,kappa = d['reduced_G'],d['G'],d['kappa']
    gamma = p['cost']['discount_rate']
    drift = d['workload_brownian_law']['drift']
    beta,H,P,b,q,gain,cone = control_matrices(g,G,kappa)
    trace = path_tests(g,beta,H,P,gain,kappa)
    base = dot(kappa,drift)/gamma**2
    lower_wire,policy_left,policy_right = base,base,base
    lower_lo,lower_hi = base,base
    upper_lo,upper_hi = F(0),F(0)
    spans,fine = [],[]
    for j,(m,v) in enumerate(zip(drift,c['var'])):
        lo,hi = root_interval(m,v,gamma)
        u,w = root_interval(-m,v,gamma)
        a,z = deficit_wire(m,v,gamma,lo,hi)
        lo,hi = max(lo,a),min(hi,z)
        # W(T) has mean a+d/gamma. Independently solve the upward-extremum quadratic.
        u,w = max(u,lo+m/gamma),min(w,hi+m/gamma)
        need(lo<=hi and 0<=u<=w,'independent upper-workload root')
        spans.append([pair(a),pair(z)])
        fine.append([pair(lo),pair(hi)])
        lower_wire += b[j]*a/gamma
        lower_lo += b[j]*lo/gamma
        lower_hi += b[j]*hi/gamma
        policy_left += kappa[j]*a/gamma
        policy_right += kappa[j]*z/gamma
        upper_lo += kappa[j]*u/gamma
        upper_hi += kappa[j]*w/gamma
    lb = outward(max(F(0),lower_wire),False)
    ub = outward(policy_right,True)
    policy_lb = outward(policy_left,False)
    lower_lo,lower_hi = max(F(0),lower_lo),max(F(0),lower_hi)
    need(0<=lb<=lower_lo<=lower_hi and policy_lb<=upper_lo<=upper_hi<=ub and lb<=ub,'outward objective containment')
    error = max(lower_hi-lb,ub-upper_lo,upper_hi-policy_lb)
    n = len(kappa)
    value = None
    if n==1:
        need(drift==[F(-1,32)] and c['var']==[F(13,4)] and gamma==F(5,8) and kappa==b==[F(9,8)],'scalar calibration')
        s,t = [1+v*200/9 for v in (upper_lo,upper_hi)]
        need(0<s and s*s<=4161<=t*t and float(upper_lo)==float(upper_hi),'scalar algebraic expression or rounding')
        value = F(float(upper_lo))
        need(lb<=value<=ub,'rounded scalar point outside bounds')
        error = max(error,abs(upper_hi-value),abs(upper_lo-value))
    else:
        need(lower_hi<upper_lo,'expected positive multidimensional gap')
    need(error<F(1,2**41),'objective precision')
    ev = {'optimal_policy':{'diagonal':[pair(v) for v in beta],'P':pairs(P),'contraction':pair(q),'rule':LEAST},
          'upper_policy':{'gain':pairs(gain),'rule':UPPER,'cost_interval':[policy_lb,ub]},
          'full_from_reduced_positions':ref['construction']['witness']['retained_full_positions'],'full_from_reduced_rule':LIFT,
          'reduced_from_full_coefficients':pairs(cone),'a_intervals':spans,'base':pair(base),'normalized_column_costs':[pair(v) for v in b],
          'value_formula':'B0+kappa.a/gamma' if n==1 else None,'precision':PRECISION,'information':INFO}
    summaries = {'model_scope':scope(),'covariance_tests':c['gates'],'rate_sequence_r0':pair(c['r0']),'cost_gap_upper_bound':ub-lb,
                 'scalar_value_algebraic':n==1,'statistical_trials':0,'network_dimensions':ref['scale'],'actual_parameter_ranges':ref['construction']['actual_ranges']}
    result = {'status':'ok','claim':'selected_model_bounds','objective_sense':'minimize','bound_scope':'selected_source_model','lower_bound':lb,'upper_bound':ub,'value':value,'evidence':ev,'measurements':summaries}
    numeric = {'lower_expression_interval':[pair(lower_lo),pair(lower_hi)],'feasible_policy_cost_interval':[pair(upper_lo),pair(upper_hi)],
               'mean_deficit_intervals':fine,'maximum_rounding_error_bound':pair(error),'reporting_quantum':pair(F(1,2**42)),
               'optimal_cost_gap_upper_bound':ub-lb,'scalar_formula':'9*(sqrt(4161)-1)/200' if n==1 else None,'polygonal_diagnostic':trace}
    return result,numeric


def edit(obj,path,value=None,drop=False):
    result = obj.copy()
    key = path[0]
    if len(path)>1:
        result[key] = edit(obj[key],path[1:],value,drop)
    elif drop:
        del result[key]
    else:
        result[key] = value
    return result


def rejected(fn,*args):
    try:
        fn(*args)
    except (TypeError,KeyError,IndexError,ValueError,ArithmeticError):
        return 1
    raise ValueError('negative fixture accepted')


def bind_result(proposal,history,expected):
    need(type(history) is list and len(history)==0,'unexpected oracle history')
    match(proposal,expected,'proposal')


def regressions(ref,expected,actual_parameters):
    inst,prop = wire(ref),wire(expected)
    p = inst['parameters']
    # Enumerating every extension as though it were a parameter group broke older checkers.
    flat = {key:actual_parameters[group][key] for group,key in zip(GROUPS,('activity_buffer','rate_sequence','discount_rate','row_scales','C','basic_servers'))}
    count = rejected(bind_instance,edit(inst,['parameters'],flat),ref)
    for group in GROUPS:
        count += rejected(bind_instance,edit(inst,['parameters',group],drop=True),ref)
    for obj in ('rate_sequence','standardized_times'):
        for key in p['primitives'][obj]:
            count += rejected(bind_instance,edit(inst,['parameters','primitives',obj,key],drop=True),ref)
    for key in p['derived']:
        count += rejected(bind_instance,edit(inst,['parameters','derived',key],drop=True),ref)
    count += rejected(bind_instance,edit(inst,['parameters','selection','basic_servers'],drop=True),ref)
    bad = [(['network','activity_buffer','1'],0),(['network','activity_buffer'],{str(j):1 for j in range(p['network']['activity_count'])}),
           (['network','activity_server','1'],True),(['network','server_ones',0],1.0),(['primitives','rate_sequence'],'affine'),
           (['primitives','rate_sequence','service_offset',0],0.25),(['primitives','standardized_times','arrival_second_moment',0],0.5),
           (['primitives','standardized_times','service_second_moment'],p['primitives']['standardized_times']['arrival_second_moment']),
           (['cost','discount_rate'],0),(['workload','row_scales',0],4),(['derived','C',0,0],True),(['derived','A',0,0],1.0),
           (['derived','R',0,0],0),(['derived','lambda',0],0),(['derived','mu',0],0),(['derived','squared_cv','service',0],0),
           (['derived','nominal_allocation','allocation',0],0),(['derived','theta',0],7),(['derived','Sigma',0,0],0),
           (['derived','partitioned_matrices','K',0,0],0),(['derived','local_programs',0,'basic',0],0),(['derived','local_duals',0,'z',0],7),
           (['derived','counts','external'],-1),(['derived','M',0,0],7),(['derived','Pi',0,0],7),(['derived','G',0,0],7),
           (['derived','kappa',0],0),(['derived','minimizing_buffer',0],0),(['selection','basic_servers',0],0),(['derived','reduced_G',0,0],7),
           (['derived','workload_brownian_law','initial',0],1),(['derived','workload_brownian_law','drift',0],9),(['derived','workload_brownian_law','covariance_rate',0,0],0)]
    for path,val in bad:
        count += rejected(bind_instance,edit(inst,['parameters']+path,val),ref)
    for path,val in ((['size'],'other'),(['instance_id'],'small_04'),(['scale','activities'],0),(['construction','provenance'],'reported paper observations'),
                     (['construction','actual_ranges','holding',0],0),(['construction','witness','allocation',0],0),(['construction','witness','dual_denominator'],0),
                     (['construction','witness','class_dual_numerators',0],0),(['construction','witness','retained_full_positions',0],0)):
        count += rejected(bind_instance,edit(inst,path,val),ref)
    changed = edit(inst,['parameters','cost','class_holding_rates'],[2*v for v in p['cost']['class_holding_rates']])
    changed = edit(changed,['parameters','derived','kappa'],[2*v for v in p['derived']['kappa']])
    count += rejected(reconstruct,changed)
    idle = ['parameters','selection','retained_idle_server']
    count += rejected(bind_instance,edit(inst,idle,1,drop=('retained_idle_server' in p['selection'])),ref)
    step = 2.0**-42
    wrong = [(['claim'],'global_optimum'),(['claim'],'statistical_policy_evaluation'),(['status'],'unresolved'),(['bound_scope'],'original_model'),(['objective_sense'],'maximize'),
             (['lower_bound'],prop['lower_bound']+step),(['upper_bound'],prop['upper_bound']-step),
             (['evidence','upper_policy','cost_interval',0],prop['evidence']['upper_policy']['cost_interval'][0]+step),(['evidence','base'],[99,1]),
             (['evidence','a_intervals',0,1],[99,1]),(['evidence','normalized_column_costs',0],[0,1]),(['evidence','upper_policy','gain',0,0],[0,1]),
             (['evidence','optimal_policy','P',0,0],[1,1]),(['evidence','optimal_policy','contraction'],[1,1]),(['evidence','reduced_from_full_coefficients',0,0],[-1,1]),
             (['evidence','upper_policy','rule'],'Observe only endpoints.'),(['evidence','optimal_policy','rule'],'Use the next increment.'),
             (['evidence','information'],'Observe the future minimum before acting.'),(['measurements','model_scope','selected_model_id'],'physical'),
             (['measurements','model_scope','source_pages',0],65),(['measurements','model_scope','full_selected_domain'],False),(['measurements','statistical_trials'],1)]
    if inst['instance_id']=='small_01':
        old = p['selection']['retained_idle_server']
        other = 3-old
        need(p['derived']['G'][0][old-1]==p['derived']['G'][0][other-1],'equal idle column fixture')
        count += rejected(bind_instance,edit(inst,idle,other),ref)
        count += rejected(bind_instance,edit(inst,['construction','witness','retained_full_positions'],[other]),ref)
        wrong.extend([(['evidence','full_from_reduced_positions'],[other]),(['evidence','full_from_reduced_positions'],[1,2]),(['value'],prop['value']+2.0**-51)])
    else:
        wrong.append((['value'],prop['upper_bound']))
    for path,val in wrong:
        count += rejected(bind_result,edit(prop,path,val),[],expected)
    count += rejected(bind_result,prop,[{}],expected)
    count += rejected(external_case,4,[(1,0),(0,1),(3,2)])
    count += rejected(external_case,3,[(1,0),(2,0)])
    need(covariance_domain([0,1],[1])=={'class_positive_definite':False,'workload_positive_definite':True} and not covariance_domain([0],[0])['workload_positive_definite'],'separate covariance gates')
    return count


def verify(instance,proposal,history):
    try:
        need(type(history) is list and len(history)==0,'zero native calls required by this implementation')
        ref,c = reconstruct(instance)
        expected,numeric = objective(ref,c)
        bind_result(proposal,history,expected)
        numeric['negative_fixtures_rejected'] = regressions(ref,expected,instance['parameters'])
        p = ref['parameters']
        d,con = p['derived'],ref['construction']
        ranges = con['actual_ranges']
        slack = [s for s in c['slack'] if s>0]
        model_scope = scope()
        model_scope['source_pages'] = sorted(set(PAGES).union((10,12,13,35)))
        measures = {
            'scale':{'instance_id':ref['instance_id'],'tier':ref['size'],'dimensions':ref['scale'],'counts':d['counts'],'case':c['case'],'nonbasic_consumption_by_processing':c['cross'],
                     'metric':'Finite network input dimensions. Control values and time-indexed constraints range over the entire continuous half-line.'},
            'base_data':{'provenance':ORIGIN,'network':p['network'],'primitives':p['primitives'],'cost':p['cost'],'row_scales':p['workload']['row_scales'],
                         'r0':pair(c['r0']),'all_r_positive_rate_floor':pair(c['rate_floor']),'actual_ranges':ranges,
                         'renewal_design':'Independent iid sequences with common standardized draws across r. For v=m2-1 the positive atoms are 1/2 and 1+2v with masses 4v/(1+4v) and 1/(1+4v). Divide each draw by its own limit+offset/r.'},
            'witness':{'nominal_allocation':d['nominal_allocation'],'global_certificate':con['witness'],'dual_slacks':[pair(s) for s in c['slack']],
                       'local_duals':d['local_duals'],'rank_K':c['rank_K'],'dimension_R_ker_K':c['reversible'],'fiber_selection':pairs(c['phi']),
                       'selected_buffers':d['minimizing_buffer'],'selected_servers':p['selection']['basic_servers'],'position_lift':c['lift'],
                       'control_displacement_residual':0,'Sigma':d['Sigma'],'workload_law':d['workload_brownian_law'],
                       'upper_gain':expected['evidence']['upper_policy']['gain'],'full_to_reduced':expected['evidence']['reduced_from_full_coefficients']},
            'nondegeneracy':{'minimum_basic_share':ranges['basic_shares'][0],'minimum_nonbasic_slack':pair(min(slack)) if slack else None,'minimum_column_cost':ranges['column_cost'][0],
                             'class_variance_range':ranges['class_variance'],'workload_variance_range':ranges['workload_variance'],'covariance_tests':c['gates'],
                             'weighted_prefix_contraction':expected['evidence']['optimal_policy']['contraction']},
            'model_scope':model_scope,'numeric_check':numeric,'proof':PROOF}
        return wire({'passed':True,'issues':[],'status':'verified','claim':'selected_model_bounds','objective_sense':'minimize','bound_scope':'selected_source_model',
                     'value':expected['value'],'lower_bound':expected['lower_bound'],'upper_bound':expected['upper_bound'],'feasible':True,'lower_proved':True,'upper_proved':True,
                     'objective_tolerance':F(1,2**41),'evidence':expected['evidence'],'measurements':measures,'proof':PROOF})
    except (TypeError,KeyError,ValueError,IndexError,ArithmeticError) as error:
        return {'passed':False,'issues':[str(error)]}


def extension_cases(instance):
    # Canonical bounded projection also works when the supplied record already lacks both captions.
    ref,_ = reconstruct(instance)
    base = wire(ref)
    rp = ['parameters','primitives','rate_family']
    mp = ['parameters','primitives','renewal_family']
    prim = instance['parameters']['primitives']
    both = edit(edit(base,rp,prim.get('rate_family','affine rate annotation')),mp,prim.get('renewal_family','renewal annotation'))
    no_rate = edit(both,rp,drop=True)
    no_renewal = edit(both,mp,drop=True)
    neither = edit(no_rate,mp,drop=True)
    extra = edit(neither,['parameters','extra'],0)
    selection_extra = edit(neither,['parameters','selection','extra'],0)
    combined = edit(extra,['parameters','selection','extra'],{'note':[0,None]})
    captions = edit(edit(both,rp,0),mp,{'uninterpreted':[None]})
    return [both,no_rate,no_renewal,neither,extra,selection_extra,combined,captions]


def verify_extension_outputs(instance,proposal,finishes):
    # The host can supply actual advance(variant, []) responses in extension_cases order.
    try:
        need(type(finishes) is list and len(finishes)==8,'eight supplied finish records required')
        baseline = verify(instance,proposal,[])
        need(baseline['passed'],str(baseline['issues']))
        for item,finish in zip(extension_cases(instance),finishes):
            need(type(finish) is dict and finish.get('operation')=='finish','variant did not finish')
            replay = verify(item,finish['result'],[])
            need(replay==baseline,'variant finish differs from the verified baseline')
        return {'passed':True,'issues':[],'host_finish_records_checked':8}
    except (TypeError,KeyError,ValueError,IndexError,ArithmeticError) as error:
        return {'passed':False,'issues':[str(error)]}


def census(rows):
    need(len(rows)==10,'ten networks required')
    groups = {'small':[0,0],'medium':[0,0],'large':[0,0]}
    seen,distinct = set(),set()
    for ident,tier,dims,case,signature in rows:
        need(ident in CAT and ident not in seen and tier==ident.split('_')[0],'suite ID or tier')
        need(dims==CAT[ident][1] and case==('I' if dims[-1]==dims[0] else 'II'),'suite size or graph stratum')
        seen.add(ident)
        distinct.add(signature)
        groups[tier][int(case=='I')] += 1
    need(seen==set(CAT) and len(distinct)==10 and groups=={'small':[2,1],'medium':[2,2],'large':[1,2]},'tier counts, case counts or duplicate data')
    return groups


def verify_suite(records):
    try:
        need(type(records) is list and len(records)==10,'ten supplied records required')
        rows = []
        public_checks = 0
        host_finishes = 0
        for item in records:
            need(type(item) is dict,'suite record object required')
            inst,prop,history = item['instance'],item['proposal'],item['history']
            baseline = verify(inst,prop,history)
            need(baseline['passed'],str(baseline['issues']))
            variants = extension_cases(inst)
            for variant in variants:
                need(verify(variant,prop,history)==baseline,'public verifier changed under optional metadata')
                public_checks += 1
            sparse = variants[3]
            for obj in ('rate_sequence','standardized_times'):
                for key in sparse['parameters']['primitives'][obj]:
                    broken = edit(sparse,['parameters','primitives',obj,key],drop=True)
                    need(not verify(broken,prop,history)['passed'],'missing numerical primitive accepted')
            if inst['instance_id']=='small_01':
                alt = 3-sparse['parameters']['selection']['retained_idle_server']
                other = edit(sparse,['parameters','selection','basic_servers'],[alt])
                other = edit(other,['parameters','selection','retained_idle_server'],alt)
                other = edit(other,['construction','witness','retained_full_positions'],[alt])
                alt_result = verify(other,edit(prop,['evidence','full_from_reduced_positions'],[alt]),history)
                need(alt_result['passed'] and all(alt_result[key]==baseline[key] for key in ('value','lower_bound','upper_bound')),'consistent alternate idle selection rejected')
            if 'extension_finishes' in item:
                check = verify_extension_outputs(inst,prop,item['extension_finishes'])
                need(check['passed'],str(check['issues']))
                host_finishes += check['host_finish_records_checked']
            size = baseline['measurements']['scale']
            s = size['dimensions']
            dims = (s['workload'],s['buffers'],s['servers'],s['activities'],size['counts']['external'])
            data = baseline['measurements']['base_data']
            net = data['network']
            endpoints = tuple((net['activity_buffer'][str(j)],net['activity_server'][str(j)]) for j in range(1,s['activities']+1))
            signature = (endpoints,tuple(data['primitives']['rate_sequence']['service_limit']),tuple(data['cost']['class_holding_rates']))
            rows.append((size['instance_id'],size['tier'],dims,size['case'],signature))
        groups = census(rows)
        rejected(census,rows[:-1])
        rejected(census,rows[:-1]+[rows[0]])
        ident,tier,dims,case,sig = rows[0]
        rejected(census,[(ident,'other',dims,case,sig)]+rows[1:])
        rejected(census,[(ident,tier,dims,'I' if case=='II' else 'II',sig)]+rows[1:])
        rejected(census,[(ident,tier,dims,case,rows[1][4])]+rows[1:])
        return {'passed':True,'issues':[],'checked_instances':len(rows),'tier_counts':{key:sum(v) for key,v in groups.items()},'case_II_then_I':groups,
                'public_verifier_equivalence_checks':public_checks,'host_extension_finish_records_checked':host_finishes}
    except (TypeError,KeyError,ValueError,IndexError,ArithmeticError) as error:
        return {'passed':False,'issues':[str(error)]}

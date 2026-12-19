import math
import json
import hashlib
from fractions import Fraction as Q
from itertools import product

MODEL = '317c8d9d9b22e58a4ca5e77030b9df60264806ecf5a3dd9e45eaa49fe2332610'
IDS = ('small_01','small_02','small_03','medium_01','medium_02','medium_03','medium_04','large_01','large_02','large_03')
INDICES = (16,24,32,48,64,80,96,144,192,256)
MARGIN = (369,369,396,351,736,768,1168,752,1186,369)
HPC = (0,1,0,1,0,1,1,0,0,0)
CASES = ('P','T2','PP','T2T2','T2T1','T1T2','PP','T2T1','T2T2','PP')
MASK = 18446744073709551615
OPEN = ('','parameters','parameters.first_order','parameters.second_order','parameters.system_rates','parameters.renewal','parameters.derived','construction','construction.base')
ORIGIN = 'Synthetic atomic benchmark. The seed selects evaluation coordinates only.'
SPACE = 'Seven independent infinite uniform sequences. Six supply IID primitive intervals by first cumulative probability at least U. The seventh supplies the initial state and successive conditional transitions of Upsilon. All seven sequences are reused across n of this family. The entire independent Upsilon is available at time zero.'
SEQUENCE = 'At index m>=1 each speed is m*f+floor(sqrt(m))*d+1/32. The leading rate f, designated correction d, laws, discount and holding costs are fixed along this sequence.'
WITNESS = 'Both ordered endpoints are in parameters.derived.multiplicity_witnesses. Zero effort realizes the full-horizon idle cost.'
RULE = 'Zero-based class, server and mode indices. Start empty, both servers idle, in the low mode. Post all arrivals and actual departures at the same epoch together. For PP and T2T2 sample the post-event workload only on a completion at the previous mode single-activity server. For T1T2 and T2T1 sample at every event batch. Choose high at or above the integer cutoff. Retain all unfinished services. The dedicated server first takes an oldest waiting job of the dual-activity class if available. The flexible server then takes its first preferred waiting class, falling back to the other. P prefers the single-activity class. T1 targets the single-activity class and T2 targets the dual-activity class. Prefer the target when its in-system population is at least theta, and the other class otherwise. Use arrival order within class. Between events keep these assignments, with unit effort on each busy activity. Continue for all time.'
DED = 'For perm=[0,1] or [1,0], server perm[i] takes the oldest waiting class-i job whenever free. Post tied arrivals and departures together. Complete every started job and continue for all time.'
FIRST = 'Apply the continuing rule at the first arrival epoch, including all tied arrivals. Complete the jobs started at that epoch. Idle after those completions and make no further starts.'
FEAS = 'Arrivals and actual completions update remembered assignments and populations. No future draw enters dispatch. Each start uses one waiting job and unfinished service persists. The integral of each binary busy indicator starts at zero, is nondecreasing, continuous and 1-Lipschitz. Each server has at most one busy indicator at a time. I accumulates exactly on its idle intervals. On each activity the number of finished durations at its attained effort is D=S(T). Induction gives X=A-sum D>=0. The positive minimum durations make the induction locally finite on the infinite horizon. The deterministic policies may ignore Upsilon.'
PROOF = 'For each class integrate the probability that its first arrival has occurred while both first potential service epochs exceed calendar time. T_ik(t)<=t makes the resulting cost unavoidable under every admissible allocation. Tonelli and IID renewal intervals give the exact infinite-horizon discounted arrival credits. Under dedicated FCFS, completion j is at most arrival epoch j plus the sum of the first j service durations. The first-batch-only witness completes exactly its initial admissions, whose credits follow by integration over their arrival and service atoms. The continuing rule retains those jobs through completion. Each witness uses only observed arrivals, actual completions and remembered assignments. Subtracting guaranteed completion credits gives the stated upper certificates. The strict interval leaves the finite-system optimum and attainment open.'
BOX_NAMES = ('lower','upper','idle_cost','dedicated_01_upper','dedicated_10_upper','first_admission_credit','first_batch_only_cost','continuing_policy_gap_upper','expected_tail_upper','transform_0','transform_1','transform_2','transform_3','transform_4','transform_5')


def need(condition, code):
    if not condition:
        raise ValueError(code)


def array(x, count, code):
    need(type(x) is list and len(x)==count,code)
    return x


def sha(projected):
    text = json.dumps(projected,sort_keys=True,separators=(',',':'),allow_nan=False)
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def project(raw, form, path, open_paths=()):
    if type(form) is dict:
        need(type(raw) is dict,'object '+path)
        if path not in open_paths:
            need(len(raw)==len(form),'keys '+path)
        result = {}
        for k,child in form.items():
            sub = path+'.'+k if path else k
            need(k in raw,'missing '+sub)
            result[k] = project(raw[k],child,sub,open_paths)
        return result
    if type(form) is tuple:
        count,child = form
        array(raw,count,'array '+path)
        return [project(raw[i],child,path+'[]',open_paths) for i in range(count)]
    if form=='s':
        need(type(raw) is str and len(raw)<=4096,'string '+path)
    elif form=='i':
        need(type(raw) is int and raw.bit_length()<=512,'integer '+path)
    elif form=='b':
        need(type(raw) is bool,'boolean '+path)
    elif form=='z':
        need(raw is None,'null '+path)
    elif raw is not None or form!='n?':
        need(type(raw) in (int,float),'number '+path)
        need(type(raw) is not int or raw.bit_length()<=512,'numeric size '+path)
        need(math.isfinite(raw),'finite '+path)
    return raw


def group_shape(leaf):
    return {'arrival':(2,leaf),'service':(2,(2,leaf))}


def instance_form():
    pair = (2,'n')
    group = group_shape('n')
    derived = dict(alpha=pair,beta=pair,optimal_load='n',multiplicity_witnesses=(2,(2,pair)),centered_rates=group,squared_cv=group,arrival_clocks=(2,dict(i='i',rate='n')),service_clocks=(2,(2,dict(i='i',k='i',rate='n'))))
    params = dict(n='i',discount_rate='n',holding_costs=pair,first_order=group,second_order=group,system_rates=group,derived=derived,renewal=group_shape(dict(atoms=pair,probabilities=pair)),randomization=dict(initial=pair,transition=(2,pair)))
    base = dict(class_factor_numerators_over_256=(2,'i'),server_margin_numerators_over_25=(2,'i'),class1_margin_numerator_over_1600='i',initial_population=(2,'i'),classes='i',servers='i',activities='i',primitive_streams='i',sequence_extension='s',probability_space='s',witness='s')
    return dict(instance_id='s',size='s',scale='i',parameters=params,construction=dict(model_id='s',origin='s',base=base,evaluation_seed='i'))


def six(group):
    return group['arrival']+group['service'][0]+group['service'][1]


def cdf(row, u):
    need(0<u<1,'uniform coordinate')
    acc = Q(0)
    for i,mass in enumerate(row):
        acc += Q(mass)
        if acc>=u:
            return i
    raise ValueError('CDF mass')


def read(raw):
    inst = project(raw,instance_form(),'',OPEN)
    name = inst['instance_id']
    need(name in IDS,'instance_id')
    j = IDS.index(name)
    n,tier = INDICES[j],name.split('_')[0]
    p = inst['parameters']
    need(p['n']==inst['scale']==n and inst['size']==tier,'system index and tier')
    con = inst['construction']
    seed = con['evaluation_seed']
    need(0<=seed<=MASK and con['model_id']==MODEL and con['origin']==ORIGIN,'construction identity')
    c,e = 13+j%4,16+j%3
    base = con['base']
    expected_base = dict(class_factor_numerators_over_256=[25*c,25*e],server_margin_numerators_over_25=[16,9],class1_margin_numerator_over_1600=MARGIN[j],initial_population=[0,0],classes=2,servers=2,activities=4,primitive_streams=6,sequence_extension=SEQUENCE,probability_space=SPACE,witness=WITNESS)
    need(base==expected_base,'construction.base')
    f,d,r = [list(map(Q,six(p[k]))) for k in ('first_order','second_order','system_rates')]
    h,g = list(map(Q,p['holding_costs'])),Q(p['discount_rate'])
    need(min(f+r+h+[g])>0,'positive rates and costs')
    a = [sum(f[2:4]),sum(f[4:6])]
    beta = [x/a[0] for x in f[2:4]]
    need(all(f[4+k]==a[1]*beta[k] for k in (0,1)) and sum(beta)==1,'product form')
    demand = [f[i]/a[i] for i in (0,1)]
    need(sum(demand)==1,'criticality')
    gap = min(abs(f[i]-f[2+2*i+k]) for i,k in product((0,1),repeat=2))
    need(gap>0,'degeneracy')
    v = p['derived']
    need(v['alpha']==a and [Q(str(x)) for x in v['beta']]==beta,'normalized factors')
    need(v['optimal_load']==sum(demand),'static load')
    left,right = max(Q(0),demand[0]-beta[1]),min(demand[0],beta[0])
    modes = [[[Q(x) for x in row] for row in mat] for mat in v['multiplicity_witnesses']]
    need(left<right,'distinct endpoints')
    roles = []
    for mat,z in zip(modes,(left,right)):
        need(mat[0][0]*beta[0]==z,'ordered endpoints')
        for i in (0,1):
            need(min(mat[i])>=0 and sum(f[2+2*i+k]*mat[i][k] for k in (0,1))==f[i],'stored witness demand')
        need(all(mat[0][k]+mat[1][k]==1 for k in (0,1)),'stored witness capacity')
        zero = [[i,k] for i,k in product((0,1),repeat=2) if mat[i][k]==0]
        need(len(zero)==1,'stored witness support')
        roles.append(zero[0])
    need(a==[Q(x,256) for x in base['class_factor_numerators_over_256']] and beta==[Q(16,25),Q(9,25)],'service margins')
    share = Q(base['class1_margin_numerator_over_1600'],1600)
    need(demand==[share,1-share],'integer demand margins')
    need(d==[Q(1,8),Q(-5,64),Q(7+j%4,8),0,0,0],'rate limits')
    for first,limit,actual in zip(f,d,r):
        need(first+min(0,limit)>0 and actual==n*first+math.isqrt(n)*limit+Q(1,32),'rate sequence')
    center = [float(x-n*y)/math.sqrt(n) for x,y in zip(r,f)]
    need(six(v['centered_rates'])==center,'centered rates')
    clocks = v['arrival_clocks']+v['service_clocks'][0]+v['service_clocks'][1]
    for t,clock in enumerate(clocks):
        ref = dict(i=t+1,rate=r[t]) if t<2 else dict(i=(t-2)//2+1,k=t%2+1,rate=r[t])
        need(clock==ref,'clock descriptor')
    rates = [Q(rec['rate']) for rec in clocks]
    need(h[HPC[j]]==2+Q(j%3,16) and h[1-HPC[j]]==Q(24+j%4,32) and g==Q((14,15,16,18)[j%4],16),'cost data')
    aux = p['randomization']
    for row in [aux['initial']]+aux['transition']:
        need(min(row)>=0 and sum(map(Q,row))==1,'Markov probability row')
    ip = Q(2+j%4,8)
    need(aux['initial']==[ip,1-ip] and aux['transition']==[[Q(3,4),Q(1,4)],[Q(1,8),Q(7,8)]],'auxiliary law')
    states,row = [],aux['initial']
    for u in (ip,Q(7,8),Q(1,8)):
        state = cdf(row,u)
        states.append(state+1)
        row = aux['transition'][state]
    need(states==[1,2,1],'conditional auxiliary CDF')
    laws,scv = [],[]
    offsets = (17+j%3,18-j%2,22+j%3 if j>=2 else 17,17,17,17)
    for t,law in enumerate(six(p['renewal'])):
        x,w = list(map(Q,law['atoms'])),list(map(Q,law['probabilities']))
        need(0<x[0]<x[1] and min(w)>0 and sum(w)==1,'atomic support and mass')
        need(sum(b*y for b,y in zip(x,w))==1,'unit mean')
        var = sum(y*b*b for b,y in zip(x,w))-1
        need(var>0 and w[1]==Q(1,8 if t==2 and j>=2 else 4) and x[0]==1-Q(offsets[t],32),'benchmark renewal law')
        need(cdf(w,w[0])==0 and cdf(w,(1+w[0])/2)==1,'renewal CDF')
        laws.append(list(zip(x,w)))
        scv.append(var)
    need(six(v['squared_cv'])==scv,'squared CV')
    drift,variance = [],[]
    for mat in modes:
        drift.append(sum((d[i]-sum(mat[i][k]*d[2+2*i+k] for k in (0,1)))/a[i] for i in (0,1)))
        variance.append(sum((f[i]*scv[i]+sum(mat[i][k]*f[2+2*i+k]*scv[2+2*i+k] for k in (0,1)))/a[i]**2 for i in (0,1)))
    hp = int(h[1]*a[1]>h[0]*a[0])
    hi = min(range(2),key=lambda i:(drift[i],variance[i]))
    lo = 1-hi if variance[hi]>variance[1-hi] else hi
    if lo==hi:
        case = 'P' if roles[hi][0]==hp else 'T2'
    elif roles[lo][0]==roles[hi][0]:
        case = 'PP' if roles[lo][0]==hp else 'T2T2'
    else:
        case = 'T1T2' if roles[lo][0]==hp else 'T2T1'
    need(min(variance)>0 and hp==HPC[j] and case==CASES[j],'actual policy stratum')
    den = math.lcm(*[(1/x).denominator for x in a])
    theta = next(k for k in range(1,33) if k**20>=n**9)
    need((theta-1)**20<n**9<=theta**20 and Q(1,2)-Q(26,352)<Q(9,20)<Q(1,2) and 8>(5+math.sqrt(17))/2,'moment and threshold')
    fixed = dict(name=case,roles=roles,high_priority_class=hp,low=lo,high=hi,initial_mode=lo,theta=theta,weights=[int(den/x) for x in a],workload_denominator=den,rule=RULE)
    physical = [[(x/rate,w) for x,w in law] for law,rate in zip(laws,rates)]
    unit = math.lcm(*(x.denominator for law in physical for x,w in law))
    ticks = [[int(x*unit) for x,w in law] for law in physical]
    cap = sum(math.floor(14/law[0][0]) for law in physical[:2])
    need(0<cap<40000,'physical event budget')
    return dict(inst=inst,j=j,n=n,name=name,tier=tier,N={'small':48,'medium':64,'large':80}[tier],seed=seed,f=f,d=d,r=rates,h=h,g=g,a=a,beta=beta,demand=demand,modes=modes,gap=gap,width=right-left,laws=laws,scv=scv,b=drift,v=variance,fixed=fixed,physical=physical,unit=unit,ticks=ticks,cap=cap,states=states)


def scope(n):
    return dict(selected_model_id=MODEL,selected_model='Two-class, two-server queueing control problem at n. Equations (2.2)-(2.5) give D=S(T), X=A-sum D>=0 and I=t-sum T. Equation (2.6) takes inf over A^n of E integral_0^infinity exp(-gamma*t) h.X(t)/sqrt(n) dt.',selected_n=n,source_pages=[6,7,8,9,10,11,13,15],full_selected_domain=True,asymptotic_theorem_verified_by_these_instances=False,relation_to_physical_system='The selected model is the physical finite-n system itself. The two reported bounds apply directly to its full infimum. The WCP concerns a limit over n and supplies no numerical finite-system bound at this n.')


def scope_check(raw,n):
    need(type(raw['selected_n']) is int and raw['selected_n']==n,'scope.selected_n')
    need(raw['asymptotic_theorem_verified_by_these_instances'] is False,'scope.asymptotic_theorem_verified_by_these_instances')
    need(raw==scope(n),'scope.content')


def span(xs):
    return [float(min(xs)),float(max(xs))]


def design(s):
    return dict(n=s['n'],first_order_range=span(s['f']),second_order_range=span(s['d']),physical_rate_range=span(s['r']),holding_cost_range=span(s['h']),discount_rate=float(s['g']),atom_range=span([x for row in s['laws'] for x,w in row]),mass_range=span([w for row in s['laws'] for x,w in row]),squared_cv_range=span(s['scv']),minimum_demand_service_distance=float(s['gap']),transportation_segment_width=float(s['width']),maximum_arrivals_through_14=s['cap'],maximum_event_batches_through_14=2*s['cap'],ticks_per_calendar_unit=s['unit'],moment_order=8,threshold_exponent=[9,20],actual_records_in_call=1)


def guard(s,raw):
    pair,ints = (2,'n'),(2,'i')
    dual = s['fixed']['low']!=s['fixed']['high']
    bracket = dict(lower=ints,upper=ints,S_lower=pair,S_upper=pair)
    pol = dict(name='s',roles=(2,ints),high_priority_class='i',low='i',high='i',initial_mode='i',theta='i',weights=ints,workload_denominator='i',rule='s',cutoff='i' if dual else 'z',switch_bracket=bracket if dual else 'z')
    evidence = dict(policy=pol,ordered_modes=(2,(2,pair)),bound_enclosures={k:pair for k in BOX_NAMES},dedicated_rule='s',first_batch_only_rule='s',continuing_policy_cost_upper='n',policy_gap_interval=pair,feasibility='s')
    tr = dict(tick='i',arrivals=ints,completed=(2,'b'),mode='i',population=ints,assignments=ints)
    stat = dict(seed='i',horizon='i',replications='i',df='i',path_costs=(s['N'],'n'),mean='n',standard_error='n',critical_t='n',nominal_95_truncated=pair,expected_tail_interval=pair,nominal_95_with_tail=pair,event_batches_tied_batches_switches=(3,'i'),first_replication_prefix=(12,tr))
    grid = dict(step='n',end='i',iterations='i',stabilized='b',u0='n?',distance_from_u0_enclosure='n?')
    diag = dict(mode_drift=pair,mode_variance=pair,workload_at_zero=pair,scaled_limiting_value=pair,finite_difference_diagnostics=(2,grid))
    sc = dict(selected_model_id='s',selected_model='s',selected_n='i',source_pages=(8,'i'),full_selected_domain='b',asymptotic_theorem_verified_by_these_instances='b',relation_to_physical_system='s')
    ds = {k:pair for k in ('first_order_range','second_order_range','physical_rate_range','holding_cost_range','atom_range','mass_range','squared_cv_range')}
    ds.update({k:'i' for k in ('n','maximum_arrivals_through_14','maximum_event_batches_through_14','ticks_per_calendar_unit','moment_order','actual_records_in_call')})
    ds.update(discount_rate='n',minimum_demand_service_distance='n',transportation_segment_width='n',threshold_exponent=ints)
    m = dict(model_scope=sc,design=ds,workload_diagnostic=diag,truncated_policy=stat,policy_source_pages=(12,'i'),instance_sha256='s')
    return project(raw,dict(status='s',claim='s',objective_sense='s',bound_scope='s',value='z',lower_bound='n',upper_bound='n',evidence=evidence,measurements=m),'proposal')


def pt(x):
    return Q(x),Q(x)


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def sub(x,y):
    return x[0]-y[1],x[1]-y[0]


def mul(x,y):
    ends = [a*b for a in x for b in y]
    return min(ends),max(ends)


def div(x,y):
    need(y[0]*y[1]>0,'interval divisor')
    return mul(x,(Q(1)/y[1],Q(1)/y[0]))


def isum(values):
    ans = pt(0)
    for x in values:
        ans = add(ans,x)
    return ans


def sqrt_iv(x):
    unit = 1<<320
    k = math.isqrt(math.floor(Q(x)*unit*unit))
    l = Q(k,unit)
    return l,l if l*l==x else Q(k+1,unit)


def exp1(x):
    # Bound the positive Taylor series with directed fixed-point operations.
    x = Q(x)
    need(abs(x)<=512,'exponential range')
    if x==0:
        return pt(1)
    unit = 1<<320
    z = abs(x)
    shifts = 0
    while z>Q(1,8):
        z /= 2
        shifts += 1
    zl,zh = math.floor(z*unit),math.ceil(z*unit)
    lo = hi = tl = th = unit
    for k in range(1,65):
        tl = tl*zl//(k*unit)
        th = -((-th*zh)//(k*unit))
        lo += tl
        hi += th
    # For z<=1/8 the omitted tail is below 2*(1/8)^65/65! < 2^-320.
    hi += 1
    for _ in range(shifts):
        lo = lo*lo//unit
        hi = -((-hi*hi)//unit)
    box = Q(lo,unit),Q(hi,unit)
    return box if x>0 else div(pt(1),box)


def exp_iv(x):
    l = exp1(x[0])
    return l if x[0]==x[1] else (l[0],exp1(x[1])[1])


def contains(raw, target, key, width=3e-12):
    l,u = map(Q,raw)
    need(l<=target[0]<=target[1]<=u,key+' inward')
    need(u-l<=Q(width)*max(1,abs(target[0]),abs(target[1])),key+' width')


def roots(b,v,g):
    d = sqrt_iv(b*b+2*g*v)
    return div(pt(2*g),add(d,pt(b))),div(pt(-2*g),sub(d,pt(b)))


def switch(s,pol,diag):
    need(all(pol[k]==v for k,v in s['fixed'].items()),'policy definition')
    b,v,g = s['b'],s['v'],s['g']
    need(diag['mode_drift']==list(map(float,b)) and diag['mode_variance']==list(map(float,v)),'workload coefficients')
    lo,hi = pol['low'],pol['high']
    r = roots(b[hi],v[hi],g)[1]
    if lo==hi:
        need(pol['cutoff'] is None and pol['switch_bracket'] is None,'single mode')
        value = mul(pt(-v[hi]/(2*g*g)),r)
        report = dict(active_mode=hi)
    else:
        p,m = roots(b[lo],v[lo],g)
        k = pt(2*(b[lo]-b[hi])/(v[hi]-v[lo]))
        need(p[0]>0 and m[1]<0 and r[1]<0 and k[0]>0,'switch orientation')
        # At the interface let d=u_prime. Its high-side derivative is R*(d-1/g)=K*d.
        ds = div(r,mul(pt(g),sub(r,k)))
        offset,slope = sub(ds,pt(1/g)),mul(k,ds)
        ca = div(sub(slope,mul(m,offset)),sub(p,m))
        cb = div(sub(mul(p,offset),slope),sub(p,m))
        def components(z):
            back = sub(pt(0),z)
            return mul(ca,exp_iv(mul(p,back))),mul(cb,exp_iv(mul(m,back)))
        def boundary(z):
            x,y = components(pt(z))
            return add(pt(1/g),add(x,y))
        br = pol['switch_bracket']
        ends = []
        for key in ('lower','upper'):
            num,den = br[key]
            need(0<num<1<<110 and 0<den<1<<105,'bracket rational')
            ends.append(Q(num,den))
        l,u = ends
        need(0<l<u<=128 and u-l<=Q(1,1<<43),'bracket width')
        fl,fu = boundary(l),boundary(u)
        need(fl[0]>0>fu[1],'reflection bracket signs')
        factor = mul(pt(-g),mul(sub(k,r),sub(p,m)))
        contains(br['S_lower'],mul(factor,fl),'S_lower',1e-26)
        contains(br['S_upper'],mul(factor,fu),'S_upper',1e-26)
        need(br['S_lower'][1]<0<br['S_upper'][0],'reported switch signs')
        cutoff = pol['cutoff']
        scale = s['n']*pol['workload_denominator']**2
        margins = [scale*l*l-(cutoff-1)**2,cutoff**2-scale*u*u]
        need(cutoff>0 and min(margins)>0,'switch cutoff')
        report = dict(bracket=list(map(float,ends)),squared_lattice_margins=list(map(float,margins)),cutoff=cutoff)
        for _ in range(40):
            mid = (l+u)/2
            sign = boundary(mid)
            if sign[0]>0:
                l = mid
            elif sign[1]<0:
                u = mid
            else:
                break
        x,y = components((l,u))
        value = mul(pt(v[lo]/(2*g)),add(mul(p,x),mul(m,y)))
    q = 1-pol['high_priority_class']
    contains(diag['workload_at_zero'],value,'workload value')
    contains(diag['scaled_limiting_value'],mul(pt(s['h'][q]*s['a'][q]),value),'scaled limit')
    return report


def action(p,old,x,kept,arrived,done):
    # Dispatch sees only the complete observation batch and remembered assignments.
    mode = old
    case = p['name']
    gate = done[p['roles'][old][1]] if case in ('PP','T2T2') else case in ('T1T2','T2T1') and (any(arrived) or any(done))
    if gate:
        score = sum(w*q for w,q in zip(p['weights'],x))
        mode = p['low'] if score<p['cutoff'] else p['high']
    single,k = p['roles'][mode]
    jobs = list(kept)
    waiting = [x[i]-jobs.count(i) for i in (0,1)]
    need(min(waiting)>=0,'observed waiting population')
    if jobs[k]<0 and waiting[1-single]:
        jobs[k] = 1-single
        waiting[1-single] -= 1
    if jobs[1-k]<0 and sum(waiting):
        hp = p['high_priority_class']
        prefer = single if case in ('P','PP') else (hp if x[hp]>=p['theta'] else 1-hp)
        jobs[1-k] = prefer if waiting[prefer] else 1-prefer
    return mode,jobs


def physical(s,p):
    g,laws = s['g'],s['physical']
    weight = [div(pt(h/g),sqrt_iv(s['n'])) for h in s['h']]
    cache = {}
    def discount(t):
        if t not in cache:
            cache[t] = exp1(-g*t)
        return cache[t]
    one = pt(1)
    lap = [isum(mul(pt(mass),discount(t)) for t,mass in law) for law in laws]
    need(all(0<l<=u<1 for l,u in lap),'discount transforms')
    idle = isum(mul(w,sub(div(one,sub(one,q)),one)) for w,q in zip(weight,lap[:2]))
    lower = pt(0)
    for i,w in enumerate(weight):
        arrival,svc0,svc1 = laws[i],laws[2+2*i],laws[3+2*i]
        epochs = sorted({t for law in (arrival,svc0,svc1) for t,mass in law})
        for left,right in zip(epochs,epochs[1:]):
            prob = sum(mass for t,mass in arrival if t<=left)
            for srv in (svc0,svc1):
                prob *= sum(mass for t,mass in srv if t>left)
            lower = add(lower,mul(mul(w,pt(prob)),sub(discount(left),discount(right))))
    dedicated = []
    for perm in ((0,1),(1,0)):
        parts = []
        for i,k in enumerate(perm):
            q,r = lap[i],lap[2+2*i+k]
            net = div(mul(q,sub(one,r)),mul(sub(one,q),sub(one,mul(q,r))))
            parts.append(mul(weight[i],net))
        dedicated.append(isum(parts))
    credit,partition = pt(0),Q(0)
    for t in sorted({x for law in laws[:2] for x,mass in law}):
        for a in ((1,0),(0,1),(1,1)):
            prob = Q(1)
            for flag,law in zip(a,laws[:2]):
                prob *= sum(mass for x,mass in law if (x==t if flag else x>t))
            if prob:
                partition += prob
                _,jobs = action(p,p['low'],a,[-1,-1],a,[False,False])
                for k,i in enumerate(jobs):
                    if i>=0:
                        saved = isum(mul(pt(mass*prob),discount(t+x)) for x,mass in laws[2+2*i+k])
                        credit = add(credit,mul(weight[i],saved))
    need(partition==1,'first-arrival batch partition')
    first = sub(idle,credit)
    upper = tuple(min(box[k] for box in dedicated+[first]) for k in (0,1))
    tail = mul(discount(14),isum(mul(w,pt((14+1/g)/laws[i][0][0])) for i,w in enumerate(weight)))
    need(credit[0]>0 and 0<lower[0]<=lower[1]<upper[0],'physical separation')
    out = dict(lower=lower,upper=upper,idle_cost=idle,dedicated_01_upper=dedicated[0],dedicated_10_upper=dedicated[1],first_admission_credit=credit,first_batch_only_cost=first,continuing_policy_gap_upper=sub(first,lower),expected_tail_upper=tail)
    out.update({'transform_'+str(t):box for t,box in enumerate(lap)})
    return out


def check_claim(s,p,ref):
    need([p[k] for k in ('status','claim','objective_sense','bound_scope','value')]==['bounded','selected_model_bounds','minimize','selected_source_model',None],'finite-system result')
    scope_check(p['measurements']['model_scope'],s['n'])
    e = p['evidence']
    boxes = e['bound_enclosures']
    for k,box in ref.items():
        contains(boxes[k],box,k)
    need(0<p['lower_bound']==boxes['lower'][0]<boxes['upper'][1]==p['upper_bound'],'reported endpoints')
    need(p['upper_bound']==min(boxes[k][1] for k in ('dedicated_01_upper','dedicated_10_upper','first_batch_only_cost')),'selected upper witness')
    need(e['ordered_modes']==s['modes'] and e['first_batch_only_rule']==FIRST and e['dedicated_rule']==DED and e['feasibility']==FEAS,'admissible witnesses')
    need(e['policy_gap_interval']==[0,boxes['continuing_policy_gap_upper'][1]] and e['continuing_policy_cost_upper']==boxes['first_batch_only_cost'][1],'continuing policy and gap')


def near(x,y,tol,code):
    need(x is not None and abs(x-y)<=tol*max(1,abs(y)),code)


def grid(s,dx):
    # Eliminate the remote slope condition before the tridiagonal solve.
    N = round(20/dx)
    b,v,g = list(map(float,s['b'])),list(map(float,s['v'])),float(s['g'])
    policy = [0]*N
    for it in range(1,31):
        slopes,offsets = [],[]
        for i,m in enumerate(policy):
            up = (v[m]+b[m]*dx)/(2*dx**2) if i else v[m]/dx**2
            down = (v[m]-b[m]*dx)/(2*dx**2) if i else 0.0
            need(min(up,down)>=0,'grid generator')
            diag,rhs = g+up+down,i*dx
            if i==N-1:
                diag -= up
                rhs += up*dx/g
                up = 0.0
            if i:
                diag -= down*slopes[-1]
                rhs += down*offsets[-1]
            slopes.append(up/diag)
            offsets.append(rhs/diag)
        vals = [0.0]*(N+1)
        for i in range(N-1,-1,-1):
            vals[i] = offsets[i]+slopes[i]*vals[i+1]
        vals[N] = vals[N-1]+dx/g
        new = list(policy)
        for i,m in enumerate(policy):
            slope = (vals[i+1]-vals[i-1])/(2*dx) if i else 0.0
            curve = (vals[i+1]+vals[i-1]-2*vals[i])/(2*dx**2) if i else (vals[1]-vals[0])/dx**2
            if (b[1-m]-b[m])*slope+(v[1-m]-v[m])*curve < -1e-11:
                new[i] = 1-m
        if new==policy:
            return it,vals[0]
        policy = new
    return 30,None


def check_grid(row,dx,reference,box):
    it,val = reference
    need([row[k] for k in ('step','end','iterations','stabilized')]==[dx,20,it,val is not None],'grid configuration')
    if val is None:
        need(row['u0'] is None and row['distance_from_u0_enclosure'] is None,'grid iteration limit')
        return None
    near(row['u0'],val,5e-9,'grid value')
    distance = max(0.0,box[0]-row['u0'],row['u0']-box[1])
    need(row['distance_from_u0_enclosure']==distance,'grid distance')
    return abs(row['u0']-val)


def mix(counter):
    x = (counter+11400714819323198485)&MASK
    x = ((x^(x>>30))*13787848793156543929)&MASK
    x = ((x^(x>>27))*10723151780598845931)&MASK
    return x^(x>>31)


def path(s,p,rep):
    unit,end = s['unit'],14*s['unit']
    cuts = [law[0][1]*(1<<64) for law in s['laws']]
    need(all(x.denominator==1 for x in cuts),'dyadic sampling law')
    cuts = list(map(int,cuts))
    block = s['seed']+(rep<<40)
    def duration(j,l):
        need(l<1<<32,'counter block')
        return s['ticks'][j][int(mix(block+(j<<32)+l)>=cuts[j])]
    # Service epochs are absolute in each activity's own effort units.
    epoch = [duration(j,0) for j in range(6)]
    counts,effort,idle = [0]*6,[0]*6,[0,0]
    x,jobs,mode = [0,0],[-1,-1],p['initial_mode']
    g,h = float(s['g']),list(map(float,s['h']))
    terminal = math.exp(-14*g)
    last,df = 0,1.0
    batches = ties = switches = 0
    areas,credits,prefix = [],[],[]
    for _ in range(2*s['cap']+2):
        live = [None if i<0 else 2+2*i+k for k,i in enumerate(jobs)]
        t = min([epoch[0],epoch[1],end]+[last+epoch[j]-effort[j] for j in live if j is not None])
        dt = t-last
        need(dt>0,'event chronology')
        disc = math.exp(-g*(t/unit))
        areas.append(sum(hi*xi for hi,xi in zip(h,x))*df*(-math.expm1(-g*(dt/unit))))
        for k,j in enumerate(live):
            if j is None:
                idle[k] += dt
            else:
                effort[j] += dt
                need(effort[j]<=epoch[j],'missed service epoch')
        a = [int(t==epoch[i]) for i in (0,1)]
        done = [j is not None and effort[j]==epoch[j] for j in live]
        fired = [i for i in (0,1) if a[i]]+[live[k] for k in (0,1) if done[k]]
        if fired:
            for j in fired:
                counts[j] += 1
                epoch[j] += duration(j,counts[j])
            y = [counts[0]-counts[2]-counts[3],counts[1]-counts[4]-counts[5]]
            kept = [-1 if flag else who for who,flag in zip(jobs,done)]
            new,assigned = action(p,mode,y,kept,a,done)
            need(all(y[i]>=assigned.count(i) for i in (0,1)),'negative state or duplicate admission')
            need(all(i<0 or assigned[k]==i for k,i in enumerate(kept)),'preemption')
            credits.append((disc-terminal)*sum(h[i]*(y[i]-x[i]) for i in (0,1)))
            batches += 1
            ties += int(len(fired)>1)
            switches += int(new!=mode)
            x,jobs,mode = y,assigned,new
            if rep==0 and batches<=12:
                prefix.append(dict(tick=t,arrivals=a,completed=done,mode=mode,population=x,assignments=jobs))
        if t==end:
            break
        last,df = t,disc
    else:
        raise ValueError('arrival-derived event cap')
    need(all(idle[k]+effort[2+k]+effort[4+k]==end for k in (0,1)),'server effort balance')
    scale = g*math.sqrt(s['n'])
    cost = math.fsum(credits)/scale
    err = abs(cost-math.fsum(areas)/scale)
    need(cost>=0 and err<=1e-9,'area versus population jumps')
    return cost,[batches,ties,switches],prefix,err


def t975(df):
    # Invert the Student density integral from zero to the positive quantile.
    c = math.exp(math.lgamma((df+1)/2)-math.lgamma(df/2))/math.sqrt(df*math.pi)
    def density(x):
        return c*math.exp(-0.5*(df+1)*math.log1p(x*x/df))
    l,u = 1.0,3.0
    for _ in range(45):
        mid = (l+u)/2
        h = mid/512
        area = h*(density(0)+density(mid)+math.fsum((4 if i%2 else 2)*density(i*h) for i in range(1,512)))/3
        if area<0.475:
            l = mid
        else:
            u = mid
    return (l+u)/2


def replay(s,p):
    costs,events,prefix = [],[0,0,0],[]
    err = 0.0
    for rep in range(s['N']):
        cost,counts,trace,residual = path(s,p,rep)
        costs.append(cost)
        events = [x+y for x,y in zip(events,counts)]
        err = max(err,residual)
        if rep==0:
            prefix = trace
    n = len(costs)
    mean = math.fsum(costs)/n
    se = math.sqrt(math.fsum((x-mean)**2 for x in costs)/(n*(n-1)))
    return dict(costs=costs,events=events,trace=prefix,mean=mean,se=se,t=t975(n-1),err=err)


def check_stats(s,raw,ref,tail):
    n = s['N']
    need([raw[k] for k in ('seed','horizon','replications','df')]==[s['seed'],14,n,n-1],'sampling configuration')
    need(raw['first_replication_prefix']==ref['trace'] and raw['event_batches_tied_batches_switches']==ref['events'],'event replay')
    for actual,wanted in zip(array(raw['path_costs'],n,'path count'),ref['costs']):
        near(actual,wanted,2e-9,'path cost')
    mean,se,t = ref['mean'],ref['se'],ref['t']
    near(raw['mean'],mean,2e-9,'sample mean')
    near(raw['standard_error'],se,2e-10,'sample standard error')
    near(raw['critical_t'],t,2e-9,'Student quantile')
    ci = [mean-t*se,mean+t*se]
    need(raw['expected_tail_interval']==[0,tail],'tail allowance')
    for k,expected in (('nominal_95_truncated',ci),('nominal_95_with_tail',[ci[0],ci[1]+tail])):
        for x,y in zip(raw[k],expected):
            near(x,y,4e-9,'nominal interval')
    return dict(sample_count=n,seed=s['seed'],horizon=14,df=n-1,mean=mean,standard_error=se,critical_t=t,nominal_95_truncated=ci,expected_tail_upper=tail,nominal_95_with_tail=[ci[0],ci[1]+tail],event_batches_tied_batches_switches=ref['events'],max_reported_path_error=max(abs(x-y) for x,y in zip(raw['path_costs'],ref['costs'])),randomization_design='Fixed evaluation seed. SplitMix64 permutes seed + replication*2^40 + stream*2^32 + ordinal modulo 2^64. Inverse CDF uses the midpoint of each 64-bit cell. The six counters occupy disjoint ranges. Dispatch ignores the separate auxiliary process. The standard error uses the independent-replication formula. Coverage for deterministic coordinates is unavailable.')


def changed(obj,path,value=None,drop=False):
    # Call only on a named projection or an internally constructed fixed-size list.
    out = obj.copy()
    k = path[0]
    if len(path)>1:
        out[k] = changed(out[k],path[1:],value,drop)
    elif drop:
        del out[k]
    else:
        out[k] = value
    return out


def rejected(fn,code=None):
    try:
        fn()
    except (ValueError,ArithmeticError,TypeError,IndexError,KeyError) as exc:
        if code is not None:
            need(str(exc)==code,'regression diagnostic '+code)
        return 1
    raise ValueError('negative control accepted')


def historical(s):
    j = s['j']
    need(j in (4,8),'historical ID')
    wanted = Q(17*864,16384) if j==4 else Q(18*414,16384)
    delta = Q(1,1<<53) if j==4 else -Q(1,1<<54)
    bad = float(s['a'][1])*float(s['demand'][1])
    need(s['f'][1]==wanted and Q(bad)-wanted==delta,'signed historical error')
    load_error = Q(1,425*(1<<45)) if j==4 else -Q(1,450*(1<<46))
    need(delta/s['a'][1]==load_error,'historical load residual')
    for mat in s['modes']:
        need(Q(bad)-sum(x*r for x,r in zip(mat[1],s['f'][4:]))==delta,'historical class balance')
    return changed(s['inst'],('parameters','first_order','arrival',1),bad)


def key_paths(obj,prefix):
    if type(obj) is dict:
        for k,v in obj.items():
            yield prefix+(k,)
            yield from key_paths(v,prefix+(k,))
    elif type(obj) is list:
        for i,v in enumerate(obj):
            yield from key_paths(v,prefix+(i,))


def narrow(raw,pol,diag):
    s = read(raw)
    switch(s,pol,diag)
    return sha(s['inst']),physical(s,pol)


def input_tests(s,proposal,ref):
    inst = s['inst']
    params = inst['parameters']
    count = 0
    for path_key in key_paths(params,('parameters',)):
        count += rejected(lambda:read(changed(inst,path_key,drop=True)))
    flat = dict(n=s['n'],gamma=1,arrival_law='exponential',service_law='Gamma')
    count += rejected(lambda:read(dict(inst,parameters=flat)))
    for t in range(6):
        pos = ('arrival',t) if t<2 else ('service',(t-2)//2,t%2)
        for k in ('first_order','second_order','system_rates'):
            path_key = ('parameters',k)+pos
            val = math.nextafter(float(six(params[k])[t]),math.inf)
            count += rejected(lambda:read(changed(inst,path_key,val)))
            count += rejected(lambda:read(changed(inst,path_key,True)))
        path_key = ('parameters','renewal')+pos+('probabilities',1)
        count += rejected(lambda:read(changed(inst,path_key,0.5)),'atomic support and mass')
    for path_key,val in ((('size',),'wrong'),(('scale',),True),(('instance_id',),'small_04'),(('construction','origin'),'published data'),(('construction','base','initial_population'),[1,0]),(('construction','base','sequence_extension'),'constant centered rates'),(('construction','base','probability_space'),'shared uniforms across activities')):
        count += rejected(lambda:read(changed(inst,path_key,val)))
    for path_key,val in ((('n',),False),(('holding_costs',0),0),(('discount_rate',),0),(('first_order','service',0),[1]),(('renewal','arrival',0),'exponential'),(('renewal','service',0,0),{'shape':1,'scale':1}),(('renewal','arrival',0,'atoms',0),0),(('renewal','arrival',1,'atoms',1),0.125),(('randomization','initial'),[True,False]),(('randomization','transition',0),[0.75,0.5]),(('derived','alpha',0),0),(('derived','beta',0),0.5),(('derived','optimal_load',),0),(('derived','multiplicity_witnesses',1),params['derived']['multiplicity_witnesses'][0]),(('derived','centered_rates','service',0,1),0),(('derived','squared_cv','arrival',1),0),(('derived','arrival_clocks',0,'i'),True),(('derived','service_clocks',1,0,'k'),2),(('derived','service_clocks',0,0,'rate'),0)):
        count += rejected(lambda:read(changed(inst,('parameters',)+path_key,val)))
    deg = list(map(float,(s['f'][2],s['f'][5])))
    count += rejected(lambda:read(changed(inst,('parameters','first_order','arrival'),deg)),'degeneracy')
    if s['j'] in (4,8):
        count += rejected(lambda:read(historical(s)),'criticality')
    deep = 0
    for _ in range(128):
        deep = [deep]
    pol = proposal['evidence']['policy']
    diag = proposal['measurements']['workload_diagnostic']
    bound_digest = sha(inst),ref
    for extra in ([0]*513,deep):
        enlarged = dict(inst,unused=extra)
        new_params = dict(params,unused=extra)
        for k in ('first_order','second_order','system_rates','renewal','derived'):
            new_params[k] = dict(params[k],unused=extra)
        con = inst['construction']
        enlarged.update(parameters=new_params,construction=dict(con,unused=extra,base=dict(con['base'],unused=extra)))
        need(narrow(enlarged,pol,diag)==bound_digest,'extension changed physical certificate or binding')
        count += rejected(lambda:guard(s,dict(proposal,unused=extra)),'keys proposal')
        count += rejected(lambda:guard(s,dict(proposal,evidence=dict(proposal['evidence'],unused=extra))),'keys proposal.evidence')
        count += rejected(lambda:guard(s,changed(proposal,('evidence','policy','theta'),extra)),'integer proposal.evidence.policy.theta')
    return count


def event_tests():
    trial = dict(name='PP',low=0,high=1,roles=[[0,0],[0,1]],weights=[1,1],cutoff=3,theta=2,high_priority_class=0)
    for case,hp in (('PP',0),('T2T2',1)):
        q = dict(trial,name=case,high_priority_class=hp)
        joint = action(q,0,[1,2],[-1,-1],[1,1],[True,False])
        early,held = action(q,0,[0,1],[-1,-1],[0,0],[True,False])
        later = action(q,early,[1,2],held,[1,1],[False,False])
        need(joint[0]==1 and early==0 and later!=joint,'tied observations at equality')
        mode,jobs = action(q,0,[2,2],[1,-1],[1,0],[False,True])
        need(mode==0 and jobs[0]==1,'previous mode completion gate')
    need(action(trial,0,[0,1],[-1,-1],[0,1],[False,False])==(0,[1,-1]),'dedicated server precedence')
    need(action(trial,0,[0,2],[-1,-1],[0,1],[False,False])==(0,[1,1]),'flexible fallback')
    q = dict(trial,name='T2',high=0,cutoff=None,high_priority_class=1)
    need(action(q,0,[1,2],[1,-1],[0,1],[False,False])==(0,[1,1]),'threshold includes service')
    for case,hp in (('T1T2',0),('T2T1',1)):
        q = dict(trial,name=case,roles=[[0,0],[1,0]],high_priority_class=hp)
        need(action(q,0,[2,1],[1,0],[1,0],[False,False])==(1,[1,0]),'mixed mode arrival and nonpreemption')
    return 9


def binding(s,m):
    need(m['instance_sha256']==sha(s['inst']),'projected instance binding')


def numerical_tests(s,p,ref,rep,grid_refs):
    count = input_tests(s,p,ref)
    e,m = p['evidence'],p['measurements']
    pol,diag,stats = e['policy'],m['workload_diagnostic'],m['truncated_policy']
    count += rejected(lambda:binding(s,dict(m,instance_sha256='0'*64)))
    for k,val in (('selected_n',s['n']+1),('asymptotic_theorem_verified_by_these_instances',True)):
        bad = changed(p,('measurements','model_scope',k),val)
        count += rejected(lambda:check_claim(s,bad,ref),'scope.'+k)
    for k,val in (('status','unresolved'),('claim','certified_bounds'),('claim','global_optimum'),('claim','grid_optimum'),('claim','feasible_policy'),('objective_sense','maximize'),('bound_scope','original_model'),('bound_scope','other_search_grid'),('value',stats['mean']),('lower_bound',1.0),('lower_bound',diag['scaled_limiting_value'][0]),('upper_bound',stats['nominal_95_truncated'][1])):
        if p[k]!=val:
            count += rejected(lambda:check_claim(s,dict(p,**{k:val}),ref))
    for k in ('lower','upper'):
        x = math.nextafter(float(ref[k][1]),math.inf) if k=='lower' else math.nextafter(float(ref[k][0]),-math.inf)
        bad = changed(p,('evidence','bound_enclosures',k),[x,x])
        bad[k+'_bound'] = x
        count += rejected(lambda:check_claim(s,bad,ref),k+' inward')
    g = float(s['g'])
    slope = float(sum(h*r for h,r in zip(s['h'],s['r'][:2])))/math.sqrt(s['n'])
    for k,x in (('idle_cost',slope/g**2),('expected_tail_upper',slope*math.exp(-14*g)*(14/g+1/g**2)),('first_admission_credit',0),('first_batch_only_cost',0),('dedicated_01_upper',0),('dedicated_10_upper',0)):
        bad = changed(p,('evidence','bound_enclosures',k),[x,x])
        count += rejected(lambda:check_claim(s,bad,ref))
    for path_key,val in ((('policy_gap_interval',1),0),(('continuing_policy_cost_upper',),0),(('dedicated_rule',),'use upcoming service times'),(('first_batch_only_rule',),'preempt at arrival')):
        count += rejected(lambda:check_claim(s,changed(p,('evidence',)+path_key,val),ref))
    for k,val in (('theta',pol['theta']+1),('rule','observe the next duration'),('initial_mode',2)):
        count += rejected(lambda:switch(s,dict(pol,**{k:val}),diag))
    count += rejected(lambda:switch(s,pol,dict(diag,workload_at_zero=[0,0])))
    if pol['cutoff'] is not None:
        count += rejected(lambda:switch(s,dict(pol,cutoff=pol['cutoff']+1),diag),'switch cutoff')
        br = pol['switch_bracket']
        rr = Q(*br['upper'])+Q(1,1<<54)
        for modified in (dict(br,lower=br['upper']),dict(br,lower=br['upper'],upper=[rr.numerator,rr.denominator]),dict(br,S_lower=[br['S_lower'][0],0])):
            count += rejected(lambda:switch(s,dict(pol,switch_bracket=modified),diag))
    for dx,row,gr in zip((0.02,0.01),diag['finite_difference_diagnostics'],grid_refs):
        val = 0.0 if row['u0'] is None else row['u0']+0.1
        count += rejected(lambda:check_grid(dict(row,u0=val),dx,gr,diag['workload_at_zero']))
    tail = e['bound_enclosures']['expected_tail_upper'][1]
    for path_key,val in ((('mean',),rep['mean']+0.1),(('replications',),1),(('standard_error',),rep['se']+0.01),(('critical_t',),1),(('nominal_95_truncated',0),-10),(('nominal_95_with_tail',1),-10),(('expected_tail_interval',1),0),(('path_costs',0),rep['costs'][0]+0.1),(('event_batches_tied_batches_switches',0),rep['events'][0]+1),(('first_replication_prefix',0,'tick'),rep['trace'][0]['tick']+1)):
        count += rejected(lambda:check_stats(s,changed(stats,path_key,val),rep,tail))
    return count


def checked(s,p):
    m,e = p['measurements'],p['evidence']
    binding(s,m)
    need(m['design']==design(s),'design measurements')
    need(m['policy_source_pages']==[10,11,12,13,14,15,17,18,21,22,59,60],'policy pages')
    pol,diag = e['policy'],m['workload_diagnostic']
    fit = switch(s,pol,diag)
    ref = physical(s,pol)
    check_claim(s,p,ref)
    grid_refs,grid_errors = [],[]
    for dx,row in zip((0.02,0.01),diag['finite_difference_diagnostics']):
        gr = grid(s,dx)
        grid_refs.append(gr)
        grid_errors.append(check_grid(row,dx,gr,diag['workload_at_zero']))
    rep = replay(s,pol)
    boxes = e['bound_enclosures']
    stat = check_stats(s,m['truncated_policy'],rep,boxes['expected_tail_upper'][1])
    tests = numerical_tests(s,p,ref,rep,grid_refs)
    probes = event_tests()
    scale = dict(instance_id=s['name'],tier=s['tier'],n=s['n'],actual_records_in_call=1,classes=2,servers=2,activities=4,renewal_streams=6,maximum_arrivals_through_14=s['cap'],maximum_event_batches_through_14=2*s['cap'],meaning='n scales physical rates and populations. Four stochastic cumulative effort paths have an infinite time and observation-history domain at each tier.')
    base = dict(origin=ORIGIN,construction=s['inst']['construction'],parameters=s['inst']['parameters'],actual_ranges=design(s),auxiliary_CDF_probe=s['states'],sequence_proof='For every m, f+min(d,0)>0 guarantees a positive speed. The centered speed tends to d because floor(sqrt(m))/sqrt(m) tends to one and 1/(32 sqrt(m)) tends to zero.')
    witness = dict(optimal_static_load=1,normalized_class_demands=list(map(float,s['demand'])),ordered_modes=e['ordered_modes'],idle_cost=boxes['idle_cost'],dedicated_permutations=[[0,1],[1,0]],dedicated_rule=DED,dedicated_cost_upper_bounds=[boxes['dedicated_01_upper'][1],boxes['dedicated_10_upper'][1]],first_batch_rule=FIRST,first_batch_cost=boxes['first_batch_only_cost'],continuing_policy=pol,switch_check=fit,continuing_policy_cost_upper=e['continuing_policy_cost_upper'],feasibility=FEAS)
    nondeg = dict(minimum_first_order_rate_separation=float(s['gap']),transportation_segment_width=float(s['width']),minimum_variance=float(min(s['scv'])),positive_activities_per_mode=[3,3],policy_stratum=pol['name'],bound_separation=p['upper_bound']-p['lower_bound'])
    numeric = dict(enclosures=boxes,drifts=diag['mode_drift'],variances=diag['mode_variance'],workload_at_zero=diag['workload_at_zero'],scaled_limiting_value=diag['scaled_limiting_value'],grid_replay_discrepancies=grid_errors,max_area_credit_error=rep['err'],verified_path_count=s['N'],rejected_mutations=tests,event_probes=probes,instance_sha256=sha(s['inst']),proposal_sha256=sha(p),native_calls=0)
    meas = dict(scale=scale,base_data=base,witness=witness,nondegeneracy=nondeg,model_scope=scope(s['n']),numeric_check=numeric,statistics=stat,proof=PROOF)
    return dict(passed=True,issues=[],status='verified',claim='selected_model_bounds',objective_sense='minimize',bound_scope='selected_source_model',value=None,lower_bound=p['lower_bound'],upper_bound=p['upper_bound'],evidence=e,feasible=True,lower_proved=True,upper_proved=True,objective_tolerance=0.0,proof=PROOF,measurements=meas)


def verify(instance,proposal,history):
    try:
        need(type(history) is list and len(history)==0,'unexpected oracle history')
        s = read(instance)
        return checked(s,guard(s,proposal))
    except (ValueError,TypeError,IndexError,KeyError,ArithmeticError) as exc:
        return {'passed':False,'issues':[str(exc)]}


def roster(raw):
    states = [read(x) for x in array(raw,10,'collection size')]
    names,signatures = set(),set()
    tiers,cases,cross,hashes = {},{},{},{}
    for s in states:
        tier,name,case = s['tier'],s['name'],s['fixed']['name']
        sig = tuple(s['f']+s['d']+s['h']+[s['g']]+s['scv'])
        need(name not in names and sig not in signatures,'duplicate record')
        names.add(name)
        signatures.add(sig)
        tiers[tier] = tiers.get(tier,0)+1
        cases[case] = cases.get(case,0)+1
        row = cross.setdefault(tier,{})
        row[case] = row.get(case,0)+1
        hashes[name] = sha(s['inst'])
    need(names==set(IDS) and tiers=={'small':3,'medium':4,'large':3},'tier counts')
    need(cases=={'P':1,'T2':1,'PP':3,'T2T2':2,'T1T2':1,'T2T1':2},'policy counts')
    need(cross=={'small':{'P':1,'T2':1,'PP':1},'medium':{'T2T2':1,'T2T1':1,'T1T2':1,'PP':1},'large':{'T2T1':1,'T2T2':1,'PP':1}},'tier by policy')
    gap,width = min(s['gap'] for s in states),min(s['width'] for s in states)
    need(gap==Q(65,512) and width==Q(351,1600),'collection separation')
    return states,dict(actual_host_records=10,distinct_mathematical_records=len(signatures),tier_counts=tiers,policy_counts=cases,tier_by_policy=cross,minimum_rate_separation=float(gap),minimum_segment_width=float(width),instance_sha256=hashes)


def suite_guard(states,proposals):
    array(proposals,10,'proposal count')
    return [guard(s,raw) for s,raw in zip(states,proposals)]


def verify_suite(records,proposals=None,histories=None):
    try:
        states,report = roster(records)
        safe = [s['inst'] for s in states]
        count = 0
        for wrong in (safe[:-1],safe[:-1]+safe[:1],[dict(safe[0],size='wrong')]+safe[1:],[dict(safe[1],instance_id=safe[0]['instance_id'])]+safe[1:]):
            count += rejected(lambda:roster(wrong))
        for i,s in enumerate(states):
            if s['j'] in (4,8):
                bad = changed(safe,(i,),historical(s))
                count += rejected(lambda:roster(bad),'criticality')
        receipts = []
        if proposals is None:
            need(histories is None,'histories without proposals')
        else:
            if histories is not None:
                need(all(type(h) is list and len(h)==0 for h in array(histories,10,'history count')),'unexpected oracle history')
            guarded = suite_guard(states,proposals)
            deep = 0
            for _ in range(128):
                deep = {'unused':deep}
            for extension in ([0]*513,deep):
                bad = changed(guarded,(9,),dict(guarded[9],unused=extension))
                count += rejected(lambda:suite_guard(states,bad),'keys proposal')
            for s,p in zip(states,guarded):
                result = checked(s,p)
                m = result['measurements']
                nc,st = m['numeric_check'],m['statistics']
                receipts.append(dict(instance_id=s['name'],instance_sha256=nc['instance_sha256'],proposal_sha256=nc['proposal_sha256'],lower_bound=result['lower_bound'],upper_bound=result['upper_bound'],policy=s['fixed']['name'],replayed_paths=st['sample_count'],mean_through_14=st['mean'],standard_error=st['standard_error'],event_totals=st['event_batches_tied_batches_switches'],max_area_credit_error=nc['max_area_credit_error'],negative_controls=nc['rejected_mutations']))
        report.update(collection_mutations_rejected=count,verified_proposal_count=len(receipts),receipts=receipts,verification_scope='ten actual numerical proposals and instance roster' if receipts else 'instance roster only')
        return dict(report,passed=True,issues=[],receipt_kind='independent_numerical_suite' if receipts else 'independent_instance_roster',receipt_sha256=sha(report))
    except (ValueError,TypeError,IndexError,KeyError,ArithmeticError) as exc:
        return {'passed':False,'issues':[str(exc)]}

import math
from fractions import Fraction as F
from decimal import Decimal, Context, localcontext, ROUND_HALF_EVEN

DIMS = {'small_01':2,'small_02':2,'small_03':3,'medium_01':4,'medium_02':5,'medium_03':6,'medium_04':7,'large_01':8,'large_02':10,'large_03':12}
MODEL = 'c3e647c18bd4619779a606574582df4df073e505b47dc2180f3bf52c095cb4f6'
TITLE = 'Harrison–Zeevi Halfin–Whitt diffusion control for multiclass scheduling (16)–(20). b_i=-theta*mu_i-gamma_i*(y_i-u_i)-mu_i*u_i. U(y)={u<=y, sum(u)=min(sum(y),0)}. dX=b(X,pi(X))dt+Sigma dW, X(0)=x. J=E integral_0^infinity exp(-alpha*t)c·(X-pi(X))dt. V(x)=inf_pi J(x,pi) over measurable stationary feasible maps on R^m.'
RELATION = 'Centering rescales instantaneous cost on embedded queue allocations. The finite-N feasible set retains a shifted lattice and integer service counts, and the process has jump paths. Real diffusion allocations need not lift to queue allocations. The asymptotic comparison (24)–(25) supplies no numerical bound at fixed N.'
ORIGINS = ('Section 7, physical page 9: published mu, gamma, h, p, alpha and theta. Equal shares and the zero initial state are generated.','Generated action-independent two-class control.','Generated heterogeneous coefficients and state from the frozen case design.')
RULE = 'Observe the current state y at time t. Put w_j=max(sum(y),0), w_i=0 otherwise. Use u=y-w in both drift and cost at t. The rule uses no future increments.'
ORDER = 'Observe q, choose a, then apply arrival, completion and abandonment intensities conditional on this pre-event pair.'
CHOICE = 'Largest minimizer of the fixed-class discounted upper factor, chosen from base data before observing the path.'
MESH = 'P1 elements on 6 by 6 unit squares in [-3,3]^2 with the southwest to northeast diagonal. Zero killed-boundary values, consistent mass and stiffness, centroid transport and load.'
EXT = 'Row-major cells from southwest, lower triangle first. In the open box use floor-indexed cells, taking the lower triangle on its diagonal. On or outside the boundary use the fixed waiting class.'
CRITERION = 'cumulative discounted cost on each finite horizon under a common Brownian driver'
SUITE_NOTE = 'One supplied record and nine reconstructed design records. verify_suite accepts ten actual records.'
VECTORS = ('lambda','mu','gamma','h','p','x')
ROSTER_LABELS = ('missing small member','missing medium member','missing large member','duplicate ID','relabelled two-class data','downsized class dimension')


def require(condition, label):
    if not condition:
        raise ValueError(label)


def arr(obj, n, label):
    require(type(obj) is list and len(obj)==n,label)
    return obj


def num(x, label):
    require((type(x) is int and x.bit_length()<=1023) or (type(x) is float and math.isfinite(x)),label)
    return x


def vec(obj, n, label):
    return [num(x,label) for x in arr(obj,n,label)]


def rat(x):
    num(x,'finite numerical primitive')
    return F(x) if type(x) is int else F(str(x))


def same(actual, wanted, path):
    if type(wanted) is dict:
        require(type(actual) is dict and len(actual)==len(wanted),path)
        for k,v in wanted.items():
            require(k in actual,path+'.'+k)
            same(actual[k],v,path+'.'+k)
    elif type(wanted) is list:
        arr(actual,len(wanted),path)
        for i,v in enumerate(wanted):
            same(actual[i],v,path+'['+str(i)+']')
    elif type(wanted) is float:
        require(num(actual,path)==wanted,path)
    else:
        require(type(actual) is type(wanted) and actual==wanted,path)


def near(x, y, ulps, path):
    require(abs(num(x,path)-y)<=ulps*math.ulp(y),path)


def fs(values):
    return [float(v) for v in values]


def wire(v):
    return str(v.numerator)+'/'+str(v.denominator)


def wires(values):
    return [wire(v) for v in values]


def scope():
    return {'selected_model_id':MODEL,'selected_model':TITLE,'source_pages':[3,4,5,6,7,8,9,10,11,14],'full_selected_domain':True,'relation_to_physical_system':RELATION}


def fixed(j):
    return {'kind':'all_waiting_in_one_class','observation':'current_state','waiting_class_zero_based':j}


def action(y,j):
    wait=max(0,sum(y))
    return [v-wait if i==j else v for i,v in enumerate(y)]


def known_id(k):
    require(type(k) is str and len(k)<=9 and k in DIMS,'frozen instance_id')
    return k


def design(k):
    m=DIMS[k]
    v=int(k[-2:])
    units=[(1,2,3,4)[(i+v)%4] for i in range(m)]
    if k=='small_01':
        mu,g,h,p,x=[1,1.5],[0.5,1],[1,1.5],[1,1.5],[0,0]
        alpha,theta,units,origin=F(1,10),F(1),[1,1],ORIGINS[0]
    elif k=='small_02':
        mu,g,h,p,x=[1,1],[1,1],[1,1.5],[1,0.75],[0,0]
        alpha,theta,origin=F(1),F(0),ORIGINS[1]
    else:
        mu=[F((3,4,5,6,7,8)[(v+i)%6],4) for i in range(m)]
        g=[max(0,u+F((-6,-3,0,3,6)[(2*v+i)%5],8)) for i,u in enumerate(mu)]
        h=[F(4+(2*i+v)%9,8) for i in range(m)]
        p=[F(5+(i+v)%8,8) for i in range(m)]
        x=[F((-2,-1,0,1,2)[(i+v)%5],4) for i in range(m)]
        alpha,theta,origin=F(1,4),F(v%3-1,4),ORIGINS[2]
    total=sum(units)
    root=next(r*total for r in range(1,17) if (r*total)**2>=max(32,8*m))
    z=[F(w,total) for w in units]
    load=root*(root-theta)
    d={k0:list(map(F,values)) for k0,values in zip(('mu','gamma','h','p','x'),(mu,g,h,p,x))}
    d.update(m=m,z=z,alpha=alpha,theta=theta,R=load,units=units,root=root,origin=origin)
    d['lambda']=[load*s*u for s,u in zip(z,d['mu'])]
    return d


def laws(p,m):
    require(type(p) is dict and type(p['m']) is int and p['m']==m,'parameters.m')
    d={k:[rat(v) for v in vec(p[k],m,k)] for k in VECTORS}
    require(all(min(d[k])>0 for k in ('lambda','mu','p')),'positive arrivals, service and penalties')
    require(min(d['h'])>=0 and min(d['gamma'])>=0,'holding and abandonment domains')
    a,t=rat(p['alpha']),rat(p['theta'])
    require(a>0 and vec(p['e'],m,'e')==[1]*m,'discount and ones vector')
    noise=p['noise']
    require(type(noise) is dict and noise['basis']=='canonical_wiener_usual' and noise['process']=='standard_brownian','usual Wiener basis and standard Brownian process')
    loads=[l/u for l,u in zip(d['lambda'],d['mu'])]
    R=sum(loads)
    z=[v/R for v in loads]
    c=[h+g*k for h,g,k in zip(d['h'],d['gamma'],d['p'])]
    var=[2*u*s for u,s in zip(d['mu'],z)]
    require(sum(z)==1 and min(z)>0 and min(c)>0,'positive workload and effective cost')
    derived=p['derived']
    require(type(derived) is dict,'parameters.derived')
    same(derived['z'],fs(z),'derived.z')
    same(derived['c'],fs(c),'derived.c')
    stored=vec(derived['sigma_squared'],m,'derived.sigma_squared')
    signed=vec(derived['sigma'],m,'derived.sigma')
    for i,v in enumerate(var):
        require(stored[i]>0 and stored[i] in (float(v),2*float(d['mu'][i])*float(z[i])),'variance from equation (8)')
        require(abs(signed[i]) in (math.sqrt(float(v)),math.sqrt(stored[i])),'signed root magnitude')
    for name,diag in [('Sigma',signed),('Sigma_squared',stored)]:
        for i,row in enumerate(arr(derived[name],m,name)):
            same(row,[float(diag[i]) if j==i else 0.0 for j in range(m)],name)
    for i,row in enumerate(derived['Sigma']):
        for j,col in enumerate(derived['Sigma']):
            near(math.fsum(v*w for v,w in zip(row,col)),float(derived['Sigma_squared'][i][j]),4,'Sigma times its transpose')
    coeff={'intercept':fs(-t*u for u in d['mu']),'state_diagonal':fs(-g for g in d['gamma']),'action_diagonal':fs(g-u for g,u in zip(d['gamma'],d['mu']))}
    same(derived['drift'],coeff,'derived.drift')
    same(derived['cost_rate'],{'weights':fs(c)},'derived.cost_rate')
    if 'finite_system' in p:
        f=p['finite_system']
        require(type(f) is dict and type(f['N']) is int and 1<=num(f['N'],'finite_system.N'),'finite_system.N')
        n=f['N']
        same(f['rho'],float(R/n),'finite_system.rho')
        require(f['rho']>0 and float(t)<math.sqrt(n),'positive finite-system rates')
        near(float(R),n-float(t)*math.sqrt(n),4,'finite-system calibration')
    d.update(m=m,alpha=a,theta=t,R=R,z=z,c=c,var=var)
    return d


def event_check(d,root,j,event):
    n=root**2
    alloc=[math.floor(n*s) for s in d['z']]
    pop=[v+int(i==j) for i,v in enumerate(alloc)]
    require(all(u==n*s for u,s in zip(alloc,d['z'])) and sum(alloc)==min(n,sum(pop)),'integer nonidling witness')
    serve=[u*v for u,v in zip(d['mu'],alloc)]
    abandon=[g*(x-v) for g,x,v in zip(d['gamma'],pop,alloc)]
    expected={'order':ORDER,'a':alloc,'q':pop,'arrival':fs(d['lambda']),'completion':fs(serve),'abandonment':fs(abandon),'centered_cost_rate':float(sum(c*(x-v) for c,x,v in zip(d['c'],pop,alloc))/root)}
    same(event,expected,'construction.finite_event_example')
    first,second,gap=[],[],[]
    for i,(l,s,r) in enumerate(zip(d['lambda'],serve,abandon)):
        u,g,z,t=d['mu'][i],d['gamma'][i],d['z'][i],d['theta']
        y=(pop[i]-n*z)/root
        a=(alloc[i]-n*z)/root
        f=(l-s-r)/root
        v=(l+s+r)/n
        diff=t*u*(1-z)
        require(f==-t*u-g*(y-a)-u*a+diff,'first local moment and printed intercept')
        require(v==d['var'][i]+(-t*u*z+g*(y-a)+u*a)/root,'second local moment')
        first.append(float(f))
        second.append(float(v))
        gap.append(float(diff))
    return expected,{'centered_first_rate':first,'centered_second_rate':second,'finite_minus_printed_drift':gap,'cross_rate':0}


def read_record(inst):
    require(type(inst) is dict,'instance object')
    key=known_id(inst['instance_id'])
    m=DIMS[key]
    same(inst['scale'],m,'scale')
    same(inst['size'],key.split('_')[0],'size')
    p,con=inst['parameters'],inst['construction']
    d=laws(p,m)
    frozen=design(key)
    for k in VECTORS+('alpha','theta','z','R'):
        require(d[k]==frozen[k],'frozen '+k)
    root=frozen['root']
    require(type(con) is dict and p['finite_system']['N']==root**2,'frozen finite calibration')
    same(con['origin'],frozen['origin'],'primitive provenance')
    same(con['workload_units'],frozen['units'],'workload units')
    same(con['reference_root_N'],root,'calibration root')
    same(con['arrival_construction'],'Equation (11) at N=root^2 with z proportional to workload_units.','arrival construction')
    same(con['diffusion_intercept_convention'],'Printed (16), -theta*mu_i.','intercept convention')
    same(con['policy_provenance'],CHOICE,'policy provenance')
    delta=[u-g for u,g in zip(d['mu'],d['gamma'])]
    masses=[1/(d['alpha']+u) for u in d['mu']]
    A=[1+max(0,-v)*s for v,s in zip(delta,masses)]
    B=[1-max(0,v)*s for v,s in zip(delta,masses)]
    require(min(B)>0,'positive occupation denominators')
    lo=[c/a for c,a in zip(d['c'],A)]
    hi=[c/b for c,b in zip(d['c'],B)]
    j=max(i for i in range(m) if hi[i]==min(hi))
    neutral=delta[j]==0
    matched=min(lo)==hi[j]
    margins=[d['c'][i]-hi[j]*A[i] for i in range(m) if i!=j]
    direct=delta[j]>=0 and min(margins)>=0
    proved=matched or direct
    same(con['policy'],fixed(j),'construction.policy')
    states=[d['x'],[1]*m,[-1]*m,[0]*m]+[[v,w]+[0]*(m-2) for v,w in ((-1,2),(-1,1),(-2,1))]
    probes=[]
    for y in states:
        u=action(y,j)
        w=[v-s for v,s in zip(y,u)]
        require(min(w)>=0 and sum(u)==min(0,sum(y)),'nonidling witness')
        b=[-d['theta']*mu-g*v-mu*s for mu,g,v,s in zip(d['mu'],d['gamma'],w,u)]
        probes.append({'state':fs(y),'action':fs(u),'drift':fs(b),'cost_rate':float(sum(c*v for c,v in zip(d['c'],w)))})
    same(con['witness_states'],probes,'construction.witness_states')
    event,moments=event_check(d,root,j,con['finite_event_example'])
    dependent=sum(v!=0 for v in delta)
    require(min(d['var'])>0 and max(d['c'])>min(d['c']) and (dependent==0)==(key=='small_02'),'nondegeneracy')
    anchors={'small_02':(0,F(2),F(2)),'medium_01':(0,F(11,8),F(11,8)),'large_01':(0,F(11,8),F(11,8)),'medium_04':(4,F(3,2),F(53,32)),'large_02':(8,F(23,16),F(65,32))}
    require(neutral==(key in anchors),'neutral stratum')
    if neutral:
        require((j,min(lo),d['c'][j])==anchors[key] and lo[j]==hi[j]==d['c'][j],'neutral policy identity factors')
    require(matched==(key in ('small_02','medium_01','large_01')),'matching stratum')
    require(proved==(key in ('small_01','small_02','small_03','medium_01','large_01')),'dominance stratum')
    if key in ('small_01','small_03'):
        expected=(F(11,4),[F(3)]) if key=='small_01' else (F(28,11),[F(99,32),F(417,112)])
        require(j==0 and direct and (hi[j],lo[1:])==expected,'nonneutral dominance margins')
    d.update(key=key,root=root,origin=frozen['origin'],units=frozen['units'],j=j,A=A,B=B,lo=lo,hi=hi,neutral=neutral,matched=matched,direct=direct,proved=proved,margins=margins,dependent=dependent,probes=probes,event=event,moments=moments)
    return d


def columns(key,inst=None):
    if inst is None:
        d=design(key)
        col={k:fs(d[k]) for k in VECTORS}
        mu,g=col['mu'],col['gamma']
        t,a=float(d['theta']),float(d['alpha'])
        z=fs(d['z'])
        var=[2*u*s for u,s in zip(mu,z)]
        col.update(e=[1]*d['m'],N=[d['root']**2],rho=[float(d['R']/d['root']**2)],z=z,c=[b+r*v for b,r,v in zip(col['h'],g,col['p'])],sigma_squared=var,sigma=[math.sqrt(v) for v in var])
        drift={'intercept':[-t*u for u in mu],'state_diagonal':[-v for v in g],'action_diagonal':[v-u for v,u in zip(g,mu)]}
    else:
        p=inst['parameters']
        col={k:p[k] for k in VECTORS+('e',)}
        col.update({k:p['derived'][k] for k in ('c','z','sigma','sigma_squared')})
        col.update(N=[p['finite_system']['N']],rho=[p['finite_system']['rho']])
        t,a,drift=p['theta'],p['alpha'],p['derived']['drift']
    col.update(theta=[t],alpha=[a],m=[len(col['mu'])])
    col.update({'drift.'+k:v for k,v in drift.items()})
    return col


def catalog(observed):
    tiers={'small':0,'medium':0,'large':0}
    groups={'section_7':0,'analytic_control':0,'other_heterogeneous':0}
    limits,signatures={},set()
    for k,m in DIMS.items():
        row=columns(k,observed.get(k))
        require(row['m']==[m],'catalog dimension')
        tiers[k.split('_')[0]]+=1
        published=row['mu']==[1,1.5] and row['gamma']==[0.5,1] and row['p']==row['h']==[1,1.5] and row['theta']==[1] and row['alpha']==[0.1]
        group='section_7' if published else 'analytic_control' if row['mu']==row['gamma'] else 'other_heterogeneous'
        groups[group]+=1
        signatures.add(tuple(tuple(row[name]) for name in ('mu','gamma','z','c','x','alpha','theta')))
        for name,values in row.items():
            low,high=float(min(values)),float(max(values))
            if name in limits:
                low,high=min(low,limits[name][0]),max(high,limits[name][1])
            limits[name]=[low,high]
    require(tiers=={'small':3,'medium':4,'large':3} and groups=={'section_7':1,'analytic_control':1,'other_heterogeneous':8} and len(signatures)==10,'design counts and distinct data')
    require(limits['mu']==[0.75,2] and limits['gamma']==[0,2.75] and limits['theta']==[-0.25,1],'controlled coefficient ranges')
    return {'tier_counts':tiers,'strata':groups,'class_counts_by_id':dict(DIMS),'distinct_diffusions':len(signatures),'actual_parameter_ranges':limits}


def pi_interval():
    def atan(n):
        v=sum(F(1,(4*i+1)*n**(4*i+1))-F(1,(4*i+3)*n**(4*i+3)) for i in range(24))
        return v,v+F(1,97*n**97)
    a,b=atan(5)
    c,d=atan(239)
    return 16*a-4*d,16*b-4*c


def sqrt_floor(q,s):
    return math.isqrt(q.numerator*s*s//q.denominator)


def ceil_div(a,b):
    return -((-a)//b)


def prefix(weights,origin):
    mass=[0]
    moment=[0]
    for k,w in enumerate(weights,origin):
        mass.append(mass[-1]+w)
        moment.append(moment[-1]+k*w)
    return origin,mass,moment


def normal_cells(pi,b,s,folded):
    norm0=sqrt_floor(1/(2*pi[1]),s)
    norm1=sqrt_floor(1/(2*pi[0]),s)+1
    dlo,dhi=[],[]
    with localcontext(Context(prec=85,rounding=ROUND_HALF_EVEN)):
        for k in range(9*b+1):
            if folded:
                den=2*b*b*(1<<20)
                left=(den-k*k)*s//den
                right=ceil_div(den*s,den+k*k)
                for step in range(20):
                    left,right=left*left//s,ceil_div(right*right,s)
            else:
                tick=s
                if k:
                    density=(Decimal(-k*k)/Decimal(2*b*b)).exp()*s
                    tick=int(density)
                    eps=Decimal('1e-46')
                    require(int(density-eps)==tick==int(density+eps),'bilateral density tick not resolved')
                left,right=max(0,tick-1),tick+2
            dlo.append(left*norm0//s)
            dhi.append(ceil_div(right*norm1,s))
    first=0 if folded else -9*b
    leftmass=[]
    rightmass=[]
    for k in range(first,9*b):
        leftmass.append(min(dlo[abs(k)],dlo[abs(k+1)])//b)
        rightmass.append(ceil_div(max(dhi[abs(k)],dhi[abs(k+1)]),b))
    return prefix(leftmass,first),prefix(rightmass,first+1),dhi[-1]


def normal_endpoint(mean,sd,upper,folded,b,s,table):
    if sd==0:
        return max(0,mean)
    constant=max(0,mean) if folded else 0
    offset=-abs(mean) if folded else mean
    start,mass,moment=table[int(upper)]
    cut=max(0,min(len(mass)-1,ceil_div(-offset*b,sd)-start))
    total=offset*b*(mass[-1]-mass[cut])+sd*(moment[-1]-moment[cut])
    if not upper:
        return constant+max(0,total//(s*b))
    tail=ceil_div(sd*table[2],s) if folded else ceil_div(2*table[2]*(abs(mean)+9*sd),9*s)
    return constant+ceil_div(total,s*b)+tail


def is_circle(d):
    return d['theta']==0 and all(x==0 for x in d['x']) and all(u==d['alpha'] for u in d['mu'])


def integral(d,pi,folded):
    if not folded:
        den=10**50
        base=math.floor(pi[0]*den)
        require(base==math.floor(pi[1]*den),'Machin bounds at 50 decimal places')
        pi=F(base,den),F(base+1,den)
    if is_circle(d):
        s=10**55 if folded else 10**35
        return F(sqrt_floor(pi[0]/2,s),4*s)/d['alpha'],F(1+sqrt_floor(pi[1]/2,s),4*s)/d['alpha']
    n,b=(2048,512) if folded else (512,128)
    s=10**20
    tables=normal_cells(pi,b,s,folded)
    exponents=[u/d['alpha'] for u in d['mu']]
    require(all(v.denominator==1 and 1<=v<=15 for v in exponents),'OU powers for the frozen design')
    powers=[int(v) for v in exponents]
    den=n**max(powers)
    dm=math.lcm(d['theta'].denominator,*(x.denominator for x in d['x']))
    dz=math.lcm(*(z.denominator for z in d['z']))
    constant=int(-d['m']*d['theta']*dm)*den
    shifts,weights={},{}
    for r,x,z in zip(powers,d['x'],d['z']):
        a=int((x+d['theta'])*dm)
        group=(r,0 if folded else int(a<0))
        shifts[group]=shifts.get(group,0)+a
        weights[r]=weights.get(r,0)+int(z*dz)
    factors={r:den//n**r for r in weights}
    previous={r:0 for r in weights}
    old_sd=s
    low=high=0
    dv=dz*den*den
    for k in range(1,n+1):
        right={r:f*k**r for r,f in factors.items()}
        ml=mh=constant
        for (r,sign),a in shifts.items():
            ends=(a*previous[r],a*right[r])
            ml+=min(ends)
            mh+=max(ends)
        variance=dv-sum(w*right[r]*right[r] for r,w in weights.items())
        sd=math.isqrt(variance*s*s//dv)
        low+=normal_endpoint(ml*s//(dm*den),sd,False,folded,b,s,tables)
        high+=normal_endpoint(ceil_div(mh*s,dm*den),old_sd+1,True,folded,b,s,tables)
        previous,old_sd=right,sd
    return F(low,n*s)/d['alpha'],F(high,n*s)/d['alpha']


def time_integral(d,n):
    a,t0=float(d['alpha']),float(d['theta'])
    mu,z,x=map(fs,(d['mu'],d['z'],d['x']))
    terms=[]
    for k in range(1,n+1):
        v=7*k/n
        t=v*v/a
        mean=math.fsum((y+t0)*math.exp(-u*t)-t0 for u,y in zip(mu,x))
        sd=math.sqrt(math.fsum(-w*math.expm1(-2*u*t) for u,w in zip(mu,z)))
        r=abs(mean)/sd
        excess=sd*math.exp(-r*r/2)/math.sqrt(2*math.pi)-abs(mean)*math.erfc(r/math.sqrt(2))/2
        pay=max(mean,0)+max(excess,0)
        weight=1 if k==n else 2 if k%2==0 else 4
        terms.append(weight*pay*2*v*math.exp(-v*v)/a)
    return 7*math.fsum(terms)/(3*n)


def rounded_interval(low,high):
    a=math.nextafter(float(low),-math.inf) if low else 0.0
    b=math.nextafter(float(high),math.inf) if high else 0.0
    require(0<=F(a)<=low<=high<=F(b),'outward binary64 endpoints')
    return [a,b]


def scalar_check(d,pi,box):
    require(d['mu']==d['gamma']==[1,1] and d['x']==[0,0] and d['theta']==0 and d['alpha']==1 and d['c']==[2,F(9,4)],'analytic hypotheses')
    v=float(2*box[0])
    l=(F(v)+F(math.nextafter(v,-math.inf)))/2
    h=(F(v)+F(math.nextafter(v,math.inf)))/2
    require(float(2*box[1])==v and 8*l*l<pi[0]<=pi[1]<8*h*h,'sqrt(pi/8) rounding midpoints')
    return v


def mesh_gate(proposal):
    rows=proposal['measurements']['section_7_policy_iteration']['iterations']
    require(type(rows) is list and 1<=len(rows)<=8,'small_01.iterations')
    for k,row in enumerate(rows):
        path='small_01.iterations['+str(k)+'].nodal_rationals'
        for i,v in enumerate(arr(row['nodal_rationals'],49,path)):
            label=path+'['+str(i)+']'
            require(type(v) is str and 3<=len(v)<=1600,label)
            a,sep,b=v.partition('/')
            magnitude=a[1:] if a.startswith('-') else a
            require(sep=='/' and magnitude.isascii() and magnitude.isdecimal() and b.isascii() and b.isdecimal(),label)
            require((magnitude=='0' or magnitude[0]!='0') and a!='-0' and b[0]!='0',label)
    # Reducedness and numerical content are checked later by string equality only.


def mesh_triangles():
    triangles=[]
    for iy in range(-3,3):
        for ix in range(-3,3):
            sw=7*(iy+3)+ix+3
            triangles.append(([sw,sw+1,sw+8],[(-1,0),(1,-1),(0,1)],[ix+F(2,3),iy+F(1,3)]))
            triangles.append(([sw,sw+7,sw+8],[(0,-1),(-1,1),(1,0)],[ix+F(1,3),iy+F(2,3)]))
    return triangles


def exact_field(matrix,rhs):
    rows=[]
    for line,v in zip(matrix,rhs):
        augmented=line+[v]
        den=math.lcm(*(x.denominator for x in augmented))
        rows.append([int(x*den) for x in augmented])
    n=len(rows)
    for k in range(n):
        pivot=next((i for i in range(k,n) if rows[i][k]),None)
        require(pivot is not None,'rank of the interior weak equations')
        rows[k],rows[pivot]=rows[pivot],rows[k]
        for i in range(k+1,n):
            a,b=rows[k][k],rows[i][k]
            if b:
                new=[a*v-b*w for v,w in zip(rows[i],rows[k])]
                g=math.gcd(*new)
                require(g>0,'dependent interior equation')
                rows[i]=[v//g for v in new]
    values=[F(0)]*n
    for i in reversed(range(n)):
        values[i]=(F(rows[i][-1])-sum(rows[i][j]*values[j] for j in range(i+1,n)))/rows[i][i]
    require(all(sum(v*x for v,x in zip(line,values))==b for line,b in zip(matrix,rhs)),'exact weak residual')
    return values


def mesh_action(y,classes,fallback):
    a,b=y
    j=fallback
    if -3<a<3 and -3<b<3:
        x,h=math.floor(a),math.floor(b)
        j=classes[2*(6*(h+3)+x+3)+int(b-h>a-x)]
    return action(y,j)


def mesh_calc(d,cap):
    elems=mesh_triangles()
    interior=[7*b+a for b in range(1,6) for a in range(1,6)]
    idx={node:i for i,node in enumerate(interior)}
    classes=[d['j']]*72
    trace=[]
    for it in range(1,9):
        matrix=[[F(0)]*25 for row in interior]
        rhs=[F(0)]*25
        for (nodes,grad,y),j in zip(elems,classes):
            alloc=action(y,j)
            wait=[v-s for v,s in zip(y,alloc)]
            drift=[-d['theta']*u-g*w-u*s for u,g,w,s in zip(d['mu'],d['gamma'],wait,alloc)]
            rate=sum(c*w for c,w in zip(d['c'],wait))
            for node,gi in zip(nodes,grad):
                if node in idx:
                    i=idx[node]
                    rhs[i]+=rate/6
                    for neighbor,gj in zip(nodes,grad):
                        if neighbor in idx:
                            stiffness=sum(v*a*b for v,a,b in zip(d['var'],gi,gj))/4
                            transport=sum(b*g for b,g in zip(drift,gj))/6
                            mass=d['alpha']*F(1+int(node==neighbor),24)
                            matrix[i][idx[neighbor]]+=stiffness-transport+mass
        field=[F(0)]*49
        for node,v in zip(interior,exact_field(matrix,rhs)):
            field[node]=v
        improved=[]
        for nodes,grad,y in elems:
            slopes=[sum(field[node]*g[i] for node,g in zip(nodes,grad)) for i in range(2)]
            scores=[c+(u-g)*s for c,u,g,s in zip(d['c'],d['mu'],d['gamma'],slopes)]
            improved.append(int(scores[1]<=scores[0]))
        changes=sum(j!=k for j,k in zip(classes,improved))
        trace.append({'iteration':it,'class_changes':changes,'evaluated_classes':classes,'nodal_rationals':wires(field)})
        if changes==0 or it==8:
            rule=dict(fixed(d['j']),kind='triangular_feedback',triangle_classes=improved)
            for y in [elem[2] for elem in elems]+[[0.5,0.5],[0.25,0.75],[-3,1],[3,2],[-5,2],[5,-2]]:
                u=mesh_action(y,improved,d['j'])
                require(all(s<=v for s,v in zip(u,y)) and sum(u)==min(0,sum(y)),'extended triangle policy')
            return {'mesh':MESH,'extension':EXT,'iterations':trace,'status':'mesh_policy_stable' if changes==0 else 'iteration_cap','last_improved_policy':rule,'initial_action':fs(mesh_action(d['x'],improved,d['j'])),'mesh_value_at_origin':float(field[24]),'mesh_value_scope':'approximate killed-domain value for the last evaluated mesh policy','full_diffusion_policy_cost_upper_bound':cap}
        classes=improved
    raise ValueError('mesh iteration cap')


def calculation(d,summary):
    pi=pi_interval()
    coarse=integral(d,pi,False)
    fine=integral(d,pi,True)
    kl,kh=coarse
    require(0<kl<=fine[0]<=fine[1]<=kh,'independent reference interval containment')
    j,lo,hi=d['j'],d['lo'],d['hi']
    scheduling=(kl*min(lo),kh*hi[j])
    exhibited=(kl*lo[j],kh*hi[j])
    lb,ub=rounded_interval(*scheduling)
    pl,pu=rounded_interval(*exhibited)
    analytic=is_circle(d) and d['matched']
    value=scalar_check(d,pi,fine) if analytic else None
    if analytic:
        require(float(scheduling[0])==value==float(scheduling[1]),'independent scalar and coarse endpoints')
    identity='V = J = '+wire(min(lo))+' K' if d['matched'] else 'V = J' if d['direct'] else None
    ev={'policy':fixed(j),'state_action_rule':RULE,'initial_action':d['probes'][0]['action'],'witness_states':d['probes'],'reference_K_interval':wires(coarse),'lower_factors':wires(lo),'upper_factors':wires(hi),'scheduling_endpoints_rational':wires(scheduling),'fixed_policy_cost_endpoints_rational':wires(exhibited),'fixed_policy_cost_lower_bound':pl,'fixed_policy_cost_upper_bound':pu,'fixed_policy_cost_identity':'J = '+wire(d['c'][j])+' K' if d['neutral'] else None,'optimal_value_identity':identity,'matching_reference_factors':d['matched'],'policy_proved_optimal':d['proved'],'pathwise_optimal':True if d['proved'] else None,'pathwise_criterion':CRITERION,'policy_optimality_status':'proved' if d['proved'] else 'open','analytic_value':'sqrt(pi/8)' if analytic else None}
    size={'classes':d['m'],'brownian_coordinates':d['m'],'overloaded_action_dimension':d['m']-1,'minimum_covariance_eigenvalue':float(min(d['var'])),'cost_spread':float(max(d['c'])-min(d['c'])),'control_dependent_drift_coordinates':d['dependent']}
    times=[time_integral(d,n) for n in (384,768)]
    tol=2e-8*(1+times[1])
    require(abs(times[0]-times[1])<2e-6*(1+times[1]) and float(fine[0])-tol<=times[1]<=float(fine[1])+tol,'time-domain quadrature cross-check')
    tail=math.exp(-49)*(1+sum(max(abs(float(x)),abs(float(d['theta']))) for x in d['x']))/float(d['alpha'])
    meas={'size':size,'suite':summary,'suite_provenance':SUITE_NOTE,'model_scope':scope(),'finite_pre_event_moments':d['moments'],'reference_time_cells':0 if analytic else 512,'reference_normal_cells':0 if analytic else 2304,'bound_width':ub-lb,'sample_paths':0,'oracle_batches':0,'statistical_precision':None}
    if d['key']=='small_01':
        cap=rounded_interval(0,kh*max(hi))[1]
        meas['section_7_policy_iteration']=mesh_calc(d,cap)
    top={'status':'bounded','claim':'selected_model_bounds','objective_sense':'minimize','bound_scope':'selected_source_model','value':value,'lower_bound':lb,'upper_bound':ub}
    return {'top':top,'evidence':ev,'measures':meas,'times':times,'tail':tail,'fine':fine}


def compare_report(r,ctx):
    top=ctx['top']
    require(type(r) is dict and len(r)==len(top)+2,'proposal fields')
    for k,v in top.items():
        same(r[k],v,k)
    same(r['evidence'],ctx['evidence'],'evidence')
    m=r['measurements']
    base=ctx['measures']
    require(type(m) is dict and len(m)==len(base)+1+int('validation' in m),'measurement fields')
    for k,v in base.items():
        same(m[k],v,'measurements.'+k)
    td=m['time_domain_check']
    require(type(td) is dict and len(td)==4,'time diagnostic fields')
    same(td['panels'],[384,768],'Simpson panels')
    vals=vec(td['reference_estimates'],2,'time estimates')
    for x,y in zip(vals,ctx['times']):
        near(x,y,64,'alternative normal positive-part formula')
    same(td['absolute_refinement_difference'],float(abs(vals[0]-vals[1])),'time refinement')
    near(td['tail_upper_bound'],ctx['tail'],4,'discounted time tail')
    if 'validation' in m:
        receipt=m['validation']
        require(type(receipt) is dict and len(receipt)==3,'producer annotation fields')
        same(receipt['observed_instances'],1,'producer single observation')
        same(receipt['independent_reference_interval'],wires(ctx['fine']),'producer secondary enclosure')
        labels=receipt['rejected_mutations']
        require(type(labels) is list and 0<len(labels)<=256 and all(type(s) is str and 0<len(s)<=256 for s in labels),'bounded producer annotations')


def edited(tree,path,value=None,drop=False):
    copy=tree.copy()
    key=path[0]
    if len(path)>1:
        copy[key]=edited(tree[key],path[1:],value,drop)
    elif drop:
        del copy[key]
    else:
        copy[key]=value
    return copy


def reject(check,mutant,label,log):
    try:
        check(mutant)
    except (ValueError,KeyError,IndexError,ArithmeticError,TypeError,AttributeError):
        log.append(label)
        return
    raise ValueError('accepted negative control '+label)


def invalid_edits(check,record,edits,log):
    for path,value in edits:
        reject(check,edited(record,path,value),'invalid '+'.'.join(map(str,path)),log)


def empty_history(h):
    require(type(h) is list and len(h)==0,'unexpected oracle history')


def input_controls(inst,d):
    p=inst['parameters']
    z=p['derived']
    m,j=d['m'],d['j']
    log=[]
    def parse(v):
        return laws(v,m)
    paths=('m','lambda','mu','gamma','h','p','theta','alpha','x','e','derived','derived.z','derived.c','derived.sigma_squared','derived.sigma','derived.Sigma','derived.Sigma_squared','derived.drift','derived.drift.intercept','derived.drift.state_diagonal','derived.drift.action_diagonal','derived.cost_rate','derived.cost_rate.weights','noise','noise.basis','noise.process','finite_system.N','finite_system.rho')
    for k in paths:
        reject(parse,edited(p,k.split('.'),drop=True),'missing '+k,log)
    legacy={'classes':m,'service':p['mu'],'abandonment':p['gamma'],'holding':p['h'],'abandonment_penalty':p['p'],'initial_state':p['x'],'discount':p['alpha'],'theta':p['theta'],'share_numerators':d['units'],'share_denominator':sum(d['units']),'reference_arrival_formula':'z_i mu_i (N-theta sqrt(N))'}
    reject(parse,legacy,'predecessor alias record',log)
    formula=edited(p,['lambda'],drop=True)
    formula['reference_arrival_formula']=legacy['reference_arrival_formula']
    reject(parse,formula,'arrival formula without rates',log)
    flat=edited(p,['derived','cost_rate','weights'],drop=True)
    flat['derived.cost_rate.weights']=z['c']
    reject(parse,flat,'flattened nested weights',log)
    edits=[(['m'],True),(['m'],float(m)),(['lambda'],{}),(['mu'],p['mu'][:-1]),(['lambda',0],0),(['mu',0],0),(['gamma',0],-1),(['h',0],-1),(['p',0],False),(['p',0],0),(['x',0],None),(['alpha'],0),(['theta'],'1'),(['e',0],0),(['noise','basis'],'lookahead'),(['noise','process'],'finite_paths')]
    edits.extend((['derived',k,0],0) for k in ('z','c','sigma','sigma_squared'))
    edits.extend([(['derived','Sigma',0,0],-z['sigma'][0]),(['derived','Sigma',0,1],1),(['derived','Sigma_squared',1,0],1),(['derived','Sigma_squared',0],[0]),(['derived','drift','intercept',0],z['drift']['intercept'][0]+1),(['derived','drift','state_diagonal',0],1),(['derived','drift','action_diagonal',0],z['drift']['action_diagonal'][0]+1),(['derived','cost_rate','weights',0],0),(['finite_system','N'],True),(['finite_system','rho'],p['finite_system']['rho']+0.1)])
    if d['theta']:
        edits.append((['derived','drift','intercept',0],-p['theta']*p['mu'][0]*z['z'][0]))
    invalid_edits(parse,p,edits,log)
    reject(parse,edited(edited(p,['h',0],0),['gamma',0],0),'zero effective cost',log)
    parse(edited(p,['finite_system'],drop=True))
    flip=edited(p,['derived','sigma',0],-z['sigma'][0])
    parse(edited(flip,['derived','Sigma',0,0],-z['sigma'][0]))
    edits=[(['size'],'other'),(['scale'],m-1),(['instance_id'],'small_04'),(['parameters','lambda'],[2*v for v in p['lambda']]),(['construction','origin'],'all data published'),(['construction','workload_units',0],0),(['construction','reference_root_N'],1),(['construction','policy','observation'],'next_increment'),(['construction','policy','waiting_class_zero_based'],(j+1)%m)]
    for path,v in [(['state',0],99),(['action',j],1),(['cost_rate'],0),(['drift',0],1000)]:
        edits.append((['construction','witness_states',1]+path,v))
    for path,v in [(['order'],'choose after event'),(['q',j],0),(['a',j],False),(['arrival',j],0),(['completion',j],0),(['abandonment',j],-1),(['centered_cost_rate'],0)]:
        edits.append((['construction','finite_event_example']+path,v))
    invalid_edits(read_record,inst,edits,log)
    return log


def result_controls(d,r,ctx):
    e=r['evidence']
    log=[]
    def check(candidate):
        compare_report(candidate,ctx)
    def leaf(path,val,label):
        reject(check,edited(r,path,val),label,log)
    if not d['proved']:
        leaf(['evidence','pathwise_optimal'],False,'open case asserts false pathwise optimality with both bounds intact')
        leaf(['evidence','pathwise_optimal'],True,'open case asserts proved pathwise optimality')
        leaf(['evidence','optimal_value_identity'],'V = J','open policy asserted optimal')
    if d['matched']:
        leaf(['evidence','matching_reference_factors'],False,'denied true matching factors with both identities scalar and bounds intact')
    else:
        leaf(['evidence','matching_reference_factors'],True,'unmatched factors declared equal')
    if d['proved']:
        leaf(['evidence','pathwise_optimal'],False,'denied pathwise comparison')
        leaf(['evidence','optimal_value_identity'],None,'denied scheduling identity')
    if d['neutral']:
        leaf(['evidence','fixed_policy_cost_identity'],None,'denied neutral-class cost identity')
    if d['direct'] and not d['matched']:
        leaf(['evidence','fixed_policy_cost_identity'],'J = '+wire(d['c'][d['j']])+' K','direct comparison promoted to reference identity')
    if d['key'] in ('medium_01','large_01'):
        old=edited(edited(r,['evidence','policy_proved_optimal'],False),['evidence','pathwise_optimal'],False)
        reject(check,edited(old,['evidence','optimal_value_identity'],None),'predecessor denial of 11K/8 optimality',log)
    if d['neutral'] and not d['matched']:
        reject(check,edited(r,['evidence','fixed_policy_cost_lower_bound'],drop=True),'one-sided neutral policy evaluation',log)
        leaf(['evidence','fixed_policy_cost_lower_bound'],r['lower_bound'],'scheduling lower endpoint used for policy')
        leaf(['evidence','fixed_policy_cost_endpoints_rational',0],e['scheduling_endpoints_rational'][0],'wrong rational policy endpoint')
        leaf(['evidence','optimal_value_identity'],e['fixed_policy_cost_identity'],'policy identity used for scheduling')
    edits=[(['status'],'optimal'),(['claim'],'global_optimum'),(['claim'],'grid_optimum'),(['bound_scope'],'original_model'),(['objective_sense'],'maximize'),(['lower_bound'],math.nextafter(r['lower_bound'],math.inf)),(['upper_bound'],math.nextafter(r['upper_bound'],-math.inf)),(['evidence','reference_K_interval',0],'0/1'),(['evidence','lower_factors',0],'0/1'),(['evidence','upper_factors',0],'0/1'),(['evidence','scheduling_endpoints_rational',1],'0/1'),(['evidence','fixed_policy_cost_upper_bound'],0),(['evidence','policy','observation'],'future_increment'),(['evidence','policy_proved_optimal'],not d['proved']),(['evidence','policy_optimality_status'],'open' if d['proved'] else 'proved'),(['evidence','pathwise_criterion'],'instantaneous dominance'),(['measurements','model_scope','selected_model_id'],'finite_queue'),(['measurements','model_scope','full_selected_domain'],False),(['measurements','suite','strata','analytic_control'],2),(['measurements','sample_paths'],1000),(['measurements','time_domain_check','reference_estimates',0],0)]
    if r['value'] is None:
        edits.append((['value'],r['upper_bound']))
    else:
        edits.extend([(['value'],None),(['value'],math.nextafter(r['value'],-math.inf)),(['value'],math.nextafter(r['value'],math.inf)),(['evidence','analytic_value'],None)])
    if d['key']=='small_01':
        prefix_path=['measurements','section_7_policy_iteration']
        mesh=ctx['measures']['section_7_policy_iteration']
        changes=[(['iterations',0,'nodal_rationals',0],'1/1'),(['iterations',0,'nodal_rationals',24],'999/1'),(['iterations',0,'nodal_rationals',24],'1e2'),(['iterations',0,'class_changes'],99),(['last_improved_policy','triangle_classes',0],1-mesh['last_improved_policy']['triangle_classes'][0]),(['last_improved_policy','observation'],'lookahead'),(['mesh_value_at_origin'],mesh['mesh_value_at_origin']+1),(['full_diffusion_policy_cost_upper_bound'],0),(['mesh_value_scope'],'whole-space HJB optimum')]
        edits.extend((prefix_path+path,v) for path,v in changes)
    invalid_edits(check,r,edits,log)
    reject(empty_history,[{'requests':[],'results':[],'state':None}],'spurious oracle history',log)
    return log


def extra_controls(inst,d,r,ctx):
    log=[]
    p=inst['parameters']
    changed=edited(p,['h',0],p['h'][0]+1)
    for path in [['derived','c',0],['derived','cost_rate','weights',0]]:
        changed=edited(changed,path,p['derived']['c'][0]+1)
    laws(changed,d['m'])
    reject(read_record,edited(inst,['parameters'],changed),'coherent perturbation of the frozen cost objective',log)
    if d['key']=='small_01':
        path=['measurements','section_7_policy_iteration','iterations',0,'nodal_rationals',24]
        for token in ('1e999999999','1e999999999/1','1/0','-0/1','01/1','１２/1','1/'+'1'*1600):
            reject(mesh_gate,edited(r,path,token),'bounded mesh syntax rejection '+str(len(log)),log)
        reject(lambda v:compare_report(v,ctx),edited(r,path,'0/2'),'unreduced canonical mesh token',log)
    return log


def proof_text(d,analytic):
    text='For each finite horizon the common-noise variation-of-constants formula gives X_i-Z_i=(mu_i-gamma_i) exp(-mu_i t)*w_i. Discounted convolution with nonnegative waiting has mass at most D_i/(alpha+mu_i). Monotonicity and unit Lipschitz continuity of the positive part give sum(B_i D_i)<=H<=sum(A_i D_i). Monotone convergence and positive B_i give finite expected occupation and V>=K min_i(c_i/A_i). Under the exhibited full-state policy, K c_j/A_j<=J<=K c_j/B_j. Substituting v=exp(-alpha t) covers [0,1] with measure dv/alpha. The Gaussian sum has mean -m theta+sum((x_i+theta)v^(mu_i/alpha)) and variance sum(z_i(1-v^(2mu_i/alpha))). Its positive-part expectation is increasing in mean and standard deviation. Rational cell bounds, density extrema, and Gaussian tail bounds enclose the integral. The folded calculation uses mean^+ plus the expectation of (sd G-|mean|)^+, with tail at most sd phi(9).'
    if d['neutral']:
        text+=' All waiting is placed on a zero-forcing coordinate, hence X=Z and J=c_j K.'
    if d['matched']:
        text+=' Matching lower and upper factors already bound each cumulative discounted path cost through T, giving pathwise dominance and V=J.'
    elif d['direct']:
        text+=' Delta_j>=0. For the positive excess d of fixed-policy waiting over competitor waiting, convolution comparison gives B_j int exp(-alpha t)d(t)dt<=sum_(i!=j)(A_i-B_j)D_i on every finite horizon. The competitor cost difference is at least sum_(i!=j)(c_i-c_j A_i/B_j)D_i. All margins are nonnegative, proving cumulative discounted pathwise dominance and V=J.'
    else:
        text+=' The two sufficient comparisons leave scheduling optimality of this feasible policy open.'
    if analytic:
        text+=' Here the quarter-circle integral gives V=2K=sqrt(pi/8). The exact pi interval resolves both binary64 rounding midpoints.'
    if d['key']=='small_01':
        text+=' Exact weak residuals concern the experimental killed-domain P1 calculation. The extended feedback is measurable and feasible on every real state. The all-policy occupation inequality gives its full-diffusion cost cap K max_i(c_i/B_i) without a spatial error estimate.'
    return text


def verify(instance,proposal,history):
    try:
        empty_history(history)
        key=known_id(instance['instance_id'])
        if key=='small_01':
            mesh_gate(proposal)
        d=read_record(instance)
        require(type(proposal) is dict and proposal.get('status')=='bounded','missing selected-diffusion bound certificate')
        summary=catalog({key:instance})
        ctx=calculation(d,summary)
        compare_report(proposal,ctx)
        inp=input_controls(instance,d)
        out=result_controls(d,proposal,ctx)
        if 'validation' in proposal['measurements']:
            # This checks the producer's declared inventory. Its self-report is never a proof.
            same(proposal['measurements']['validation']['rejected_mutations'],inp+list(ROSTER_LABELS)+out,'producer regression inventory')
        controls=inp+out+extra_controls(instance,d,proposal,ctx)
        e,top,fine=ctx['evidence'],ctx['top'],ctx['fine']
        j=d['j']
        scale=dict(ctx['measures']['size'],instance_id=key,tier=instance['size'],observed_instances=1,design_summary=summary,design_summary_provenance=SUITE_NOTE,policy_domain='R^m, continuous time, infinite horizon')
        bounds={k:[float(min(v)),float(max(v))] for k,v in columns(key,instance).items()}
        base={'origin':d['origin'],'primitives':{k:fs(d[k]) for k in VECTORS},'alpha':float(d['alpha']),'theta':float(d['theta']),'workload_units':d['units'],'N':d['root']**2,'rho':float(d['R']/d['root']**2),'offered_load':float(d['R']),'z':fs(d['z']),'c':fs(d['c']),'variance':fs(d['var']),'signed_multiplier':instance['parameters']['derived']['sigma'][:],'actual_ranges':bounds,'basis':'canonical_wiener_usual','noise_process':'standard_brownian','integer_pre_event_example':d['event'],'centered_moments':d['moments']}
        witness={'policy':fixed(j),'state_action_rule':RULE,'initial_action':e['initial_action'],'checked_states':d['probes'],'feasibility':'At every real y, w is nonnegative and sums to max(sum(y),0). Thus u=y-w is componentwise at most y and sums to min(sum(y),0). This continuous current-state map supplies the pre-increment action in both drift and cost.','fixed_policy_interval':[e['fixed_policy_cost_lower_bound'],e['fixed_policy_cost_upper_bound']],'fixed_policy_cost_identity':e['fixed_policy_cost_identity'],'optimal_value_identity':e['optimal_value_identity'],'pathwise_optimal':e['pathwise_optimal'],'pathwise_criterion':CRITERION,'policy_optimality_status':e['policy_optimality_status']}
        nondeg={'minimum_variance':float(min(d['var'])),'cost_spread':float(max(d['c'])-min(d['c'])),'control_dependent_coordinates':d['dependent'],'minimum_occupation_weight_B':float(min(d['B'])),'overloaded_simplex_dimension':d['m']-1,'neutral_waiting_class':d['neutral'],'reference_lower_endpoint':float(fine[0]),'scheduling_factor_gap':float(d['hi'][j]-min(d['lo']))}
        numeric={'bilateral_or_analytic_K_interval':e['reference_K_interval'],'independent_K_interval':wires(fine),'integration_interval_width':float(fine[1]-fine[0]),'time_domain_estimates':ctx['times'],'time_refinement_difference':abs(ctx['times'][0]-ctx['times'][1]),'time_tail_allowance':ctx['tail'],'A':wires(d['A']),'B':wires(d['B']),'lower_factors':wires(d['lo']),'upper_factors':wires(d['hi']),'competitor_cost_margins':wires(d['margins']),'direct_comparison':d['direct'],'matching_reference_factors':d['matched'],'scheduling_rationals':e['scheduling_endpoints_rational'],'policy_rationals':e['fixed_policy_cost_endpoints_rational'],'independent_scheduling_interval':rounded_interval(fine[0]*min(d['lo']),fine[1]*d['hi'][j]),'independent_policy_interval':rounded_interval(fine[0]*d['lo'][j],fine[1]*d['hi'][j]),'scheduling_width':top['upper_bound']-top['lower_bound'],'sample_paths':0,'oracle_batches':0,'rejected_controls':controls}
        if key=='small_01':
            mesh=ctx['measures']['section_7_policy_iteration']
            numeric['section_7']={'triangles':72,'interior_unknowns':25,'iterations':len(mesh['iterations']),'exact_weak_residual':0,'changes':[v['class_changes'] for v in mesh['iterations']],'mesh_value_at_origin':mesh['mesh_value_at_origin'],'mesh_value_scope':mesh['mesh_value_scope'],'last_improved_policy':mesh['last_improved_policy'],'extension':EXT,'full_diffusion_policy_cost_upper_bound':mesh['full_diffusion_policy_cost_upper_bound'],'whole_space_gradient_and_boundary_error':'unquantified'}
        if top['value'] is not None:
            numeric['analytic_rounding']='sqrt(pi/8), certified by strict squared-midpoint comparisons'
        proof=proof_text(d,top['value'] is not None)
        measures={'scale':scale,'base_data':base,'witness':witness,'nondegeneracy':nondeg,'model_scope':scope(),'numeric_check':numeric,'proof':proof}
        tolerance=math.ulp(top['value'])/2 if top['value'] is not None else 0.0
        return dict(top,status='verified',passed=True,issues=[],feasible=True,lower_proved=True,upper_proved=True,objective_tolerance=tolerance,observed_instances=1,evidence=e,measurements=measures,proof=proof)
    except (ValueError,KeyError,IndexError,ArithmeticError,TypeError,AttributeError) as exc:
        return {'passed':False,'issues':[str(exc)]}


def roster(instances):
    arr(instances,10,'ten actual instances')
    keys=[known_id(inst['instance_id']) for inst in instances]
    require(len(set(keys))==10,'one actual instance per frozen ID')
    parsed=[read_record(inst) for inst in instances]
    summary=catalog(dict(zip(keys,instances)))
    counts={k:sum(d[k] for d in parsed) for k in ('matched','neutral','proved','direct')}
    require(counts=={'matched':3,'neutral':5,'proved':5,'direct':5},'actual certificate strata')
    return keys,parsed,summary,counts


def verify_suite(instances,proposals=None,histories=None):
    try:
        arr(instances,10,'ten actual instances')
        inputs_only=proposals is None and histories is None
        if not inputs_only:
            arr(proposals,10,'ten actual proposals')
            arr(histories,10,'ten actual histories')
            for inst,r in zip(instances,proposals):
                if known_id(inst['instance_id'])=='small_01':
                    mesh_gate(r)
        keys,parsed,summary,counts=roster(instances)
        log=[]
        for name in ('small','medium','large'):
            i=next(i for i,inst in enumerate(instances) if inst['size']==name)
            reject(roster,instances[:i]+instances[i+1:],'missing '+name+' member',log)
        reject(roster,instances[:-1]+instances[:1],'duplicate ID',log)
        s=keys.index('small_01')
        twin=instances[:]
        twin[keys.index('small_02')]=edited(instances[s],['instance_id'],'small_02')
        reject(roster,twin,'relabelled two-class data',log)
        reject(roster,edited(instances,[0,'scale'],1),'downsized class dimension',log)
        result={'passed':True,'issues':[],'observed_instances':10,'suite':summary,'certificate_strata':counts,'rejected_roster_controls':log}
        if inputs_only:
            controls={d['key']:input_controls(inst,d) for inst,d in zip(instances,parsed)}
            return dict(result,receipt_kind='input_design_only',verified_proposal_count=0,rejected_input_controls=controls)
        receipts=[]
        for inst,r,h in zip(instances,proposals,histories):
            checked=verify(inst,r,h)
            require(checked['passed'],inst['instance_id']+' '+str(checked['issues']))
            e=checked['evidence']
            receipts.append({'id':inst['instance_id'],'value':checked['value'],'lower_bound':checked['lower_bound'],'upper_bound':checked['upper_bound'],'proved':e['policy_proved_optimal'],'pathwise':e['pathwise_optimal'],'matched':e['matching_reference_factors'],'optimal_value_identity':e['optimal_value_identity'],'fixed_policy_cost_identity':e['fixed_policy_cost_identity']})
        require(sum(r['proved'] for r in receipts)==5 and sum(r['matched'] for r in receipts)==3 and sum(r['fixed_policy_cost_identity'] is not None for r in receipts)==5,'ten verified policy strata')
        require(all(r['pathwise'] is (True if r['proved'] else None) for r in receipts) and {r['id'] for r in receipts if r['value'] is not None}=={'small_02'},'verified open cases and scalar stratum')
        path=[s,'measurements','section_7_policy_iteration','iterations',0,'nodal_rationals',24]
        label='small_01.iterations[0].nodal_rationals[24]'
        public_controls=[]
        for malformed in ('1e2','1e999999999/1'):
            # Each nested call exits at the public lexical gate, before roster or numerical work.
            bad=edited(proposals,path,malformed)
            verdict=verify_suite(instances,bad,histories)
            require(verdict=={'passed':False,'issues':[label]},'public suite coefficient rejection at '+label)
            public_controls.append({'entrypoint':'verify_suite','only_modified_field':label,'token':malformed,'issues':verdict['issues']})
        return dict(result,receipt_kind='independent_diffusion_suite',verified_proposal_count=len(receipts),receipts=receipts,public_mesh_regressions=public_controls)
    except (ValueError,KeyError,IndexError,ArithmeticError,TypeError,AttributeError) as exc:
        return {'passed':False,'issues':[str(exc)]}

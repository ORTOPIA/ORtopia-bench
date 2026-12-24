"""Construct a smooth all-stop design for the original III-05 hourly BART OD instance."""
import math
from fractions import Fraction as F
from math import comb

CASE_HASH = "2e43a2933ea9b078e326ea17aac2cbec9b809db68506568b898f583792c22151"

def cdf(t):
    # CDF of the sum of four unit uniforms, valid also outside the support.
    if t <= 0: return 0.0
    if t >= 4: return 1.0
    return sum((-1)**i*math.comb(4,i)*max(t-i,0)**4 for i in range(5))/24

def propose(case):
    from fractions import Fraction
    p = {k:float(Fraction(v)) for k,v in case['parameters'].items()}
    ngrid, nodes = 3680, 16
    length = case['loop_length_m']/1000
    step = length/ngrid
    width = case['uniform_width_m']/1000
    weights = case['od_riders_per_hour']
    mass = []
    for station in case['nodes']:
        loc = station['chainage_m']/1000
        def edge(x):
            return sum(cdf((x-loc+shift)/width+2) for shift in (-length,0,length))
        mass.append([max(0,edge((t+1)*step)-edge(t*step)) for t in range(ngrid)])
    assert all(abs(sum(row)-1)<1e-10 for row in mass)
    endpoint = [sum((sum(weights[k])+sum(row[k] for row in weights))*f[t] for k,f in enumerate(mass)) for t in range(ngrid)]
    # Midpoint OD paths, used only to propose the design. The certificate integrates the original density.
    delta = [0.]*(ngrid+1)
    dir_mass = [0.,0.]
    weighted = [[sum(mass[k][t]*weights[k][j] for k in range(len(weights))) for j in range(len(weights))] for t in range(ngrid)]
    for i,row in enumerate(weighted):
        for j in range(ngrid):
            w = sum(x*m[j] for x,m in zip(row,mass))
            dist = (j-i)%ngrid
            cw = 0 < dist <= ngrid//2
            dir_mass[0 if cw else 1] += w
            if not dist: continue
            a,b = (i,j) if cw else (j,i)
            delta[a] += w
            delta[b] -= w
            if a>b: delta[0] += w
    load = []
    flow = 0.
    for e in range(ngrid):
        flow += delta[e]
        load.append(flow)
    access=[x/(4*p['walk_kmh']) for x in endpoint]
    tau,mu=p['dwell_hours'],p['dollars_per_user_hour']
    vehicle=p['dollars_per_vehicle_hour']/mu
    stop=p['dollars_per_stop_hour']/mu
    speed=p['speed_kmh']
    controls=[0.585]*nodes
    blends=[]
    for i in range(ngrid):
        x=(i+.5)*nodes/ngrid
        u=x-int(x)
        q=u*u*(3-2*u)
        blends.append((int(x), (int(x)+1)%nodes, 1-q,q))
    active=[[(i,b,w0,w1) if a==k else (i,a,w1,w0) for i,(a,b,w0,w1) in enumerate(blends) if a==k or b==k] for k in range(nodes)]
    h=[.38,.39]
    for sweep in range(40):
        dwell=[step*(tau*c+stop+tau*vehicle*sum(1/t for t in h)) for c in load]
        for k in (range(nodes) if sweep%2==0 else reversed(range(nodes))):
            near=[controls[(k-1)%nodes],controls[(k+1)%nodes]]
            lo=max(0.30,max(near)-.28)
            hi=min(1.35,min(near)+.28)
            for _ in range(23):
                val=(lo+hi)/2
                derivative=sum(v*(access[i]-dwell[i]/(v*val+w*controls[b])**2) for i,b,v,w in active[k])
                if derivative<0: lo=val
                else: hi=val
            controls[k]=(lo+hi)/2
        invsum=sum(step/(u*controls[a]+v*controls[b]) for a,b,u,v in blends)
        trip=length*(p['dollars_per_vehicle_km']/mu+vehicle/speed)+tau*vehicle*invsum
        h=[max(p['min_headway_hours'],min(p['capacity']/cnt,math.sqrt(2*trip/cnt))) for cnt in dir_mass]
    return dict(spacing_controls_mm=[round(x*1e6) for x in controls],headway_ms=[round(x*3600000) for x in h],
                m=[1,1],T=1,periodic_interpolation='Adjacent equal-chainage knots, cubic smoothstep 3u^2-2u^3, zero endpoint derivative.',
                case_sha256=CASE_HASH)


def solve(case, direction_totals):
    """Provide directional rider and passenger-km totals with the case."""
    design=propose(case)
    par={k:F(v) for k,v in case["parameters"].items()}
    riders=list(map(F,direction_totals["directional_riders_per_hour"]))
    km=list(map(F,direction_totals["directional_passenger_km_per_hour"]))
    count=case["included_interstation_exits"]
    total_km=sum(km)
    L=F(case["loop_length_m"],1000)
    OD=case["od_riders_per_hour"]
    assert sum(riders)==count==sum(map(sum,OD)) and len(OD)==len(case["nodes"])==6
    assert case["uniform_width_m"]==2000
    def floor(q):
        return q.numerator//q.denominator
    def ceil(q):
        return -floor(-q)

    def masses(n):
        # Z is the sum of four independent Uniform(0,w) variables shifted by
        # -2w. The cumulative distribution has denominator 24*(n*w)^4 on the
        # mesh; the numerator uses integer fourth powers of truncated arguments.
        step=case["loop_length_m"]
        width=n*case["uniform_width_m"]
        den=24*width**4
        def cdf(t):
            a=t+2*width
            if a<=0:return 0
            if a>=4*width:return den
            return sum((-1)**k*comb(4,k)*max(0,a-k*width)**4 for k in range(5))
        length=n*step
        data=[]
        for node in case["nodes"]:
            origin=n*node["chainage_m"]
            edges=[sum(cdf(i*step-origin+m*length) for m in (-1,0,1)) for i in range(n+1)]
            bins=[y-x for x,y in zip(edges,edges[1:])]
            assert min(bins)>=0 and sum(bins)==den
            data.append(bins)
        return data,den

    def spacing(controls,i,n):
        # Controls are expressed in km. Grid boundaries align with all controls.
        j,r=divmod((i%n)*16,n)
        u=F(r,n)
        return controls[j]+(controls[(j+1)%16]-controls[j])*u*u*(3-2*u)

    def evaluate(controls,H,n):
        assert n%16==0 and len(controls)==16 and all(c>0 for c in controls)
        m,den=masses(n);dx=L/n
        # Origin+destination densities integrate out the other endpoint exactly.
        marg=[sum(OD[a])+sum(OD[b][a] for b in range(6)) for a in range(6)]
        walk=[F(0),F(0)]
        inv=[F(0),F(0)]
        # Subtract a common reciprocal-spacing baseline before enclosing paths.
        # Its expected path integral is the independently verified exact passenger-km.
        base=1/max(controls)
        # Dimensionless reciprocal-spacing path integrals are rounded outward on
        # a fixed integer lattice to avoid summing millions of dissimilar denominators.
        unit=10**12
        pfl=[0];pfu=[0]
        wt=10**12
        for i in range(n):
            a,b=sorted((spacing(controls,i,n),spacing(controls,i+1,n)))
            mass=sum(marg[k]*m[k][i] for k in range(6))
            # Cubic smoothstep is monotone on each pair of controls.
            walk[0]+=mass*floor(wt*a);walk[1]+=mass*ceil(wt*b)
            lower=floor(unit*dx*(1/b-base));upper=ceil(unit*dx*(1/a-base))
            assert 0<=lower<=upper
            pfl.append(pfl[-1]+lower);pfu.append(pfu[-1]+upper)
        walk=[F(z,den*wt*4*par["walk_kmh"]) for z in walk]
        inv=[base*L+F(p[-1],unit) for p in (pfl,pfu)]
        # Prefix differences bound every full cell; extending the array treats
        # trips crossing the seam without cutting a periodic integral.
        low=pfl+[pfl[-1]+v for v in pfl[1:]]
        high=pfu+[pfu[-1]+v for v in pfu[1:]]
        half=n//2;raw_lo=raw_hi=mass_sum=0
        cw_certain=ccw_certain=0;dist_lo=dist_hi=0
        for i in range(n):
            od=[sum(m[a][i]*OD[a][b] for a in range(6)) for b in range(6)]
            row=[0]*n
            for k,w in enumerate(od):
                if not w:continue
                for j,v in enumerate(m[k]):
                    if v:row[j]+=w*v
            for j,weight in enumerate(row):
                if not weight:continue
                mass_sum+=weight
                g=(j-i)%n
                # Endpoints may be anywhere in the cells. For separation g in
                # (0,n/2) the CW route contains g-1 full cells and is contained in
                # g+1 cells. The CCW case is the same path viewed backwards.
                if g==0:
                    lb=0;ub=high[i+1]-high[i]
                    dl=0;du=1
                elif g==half:
                    # The direction switches inside this cell pair. Each possible
                    # branch has its own guaranteed interior and outer envelope.
                    lb=min(low[i+half]-low[i+1],low[j+half]-low[j+1])
                    ub=max(high[i+half+1]-high[i],high[j+half+1]-high[j])
                    dl=half-1;du=half
                else:
                    if g<half:
                        start=i;delta=g;cw_certain+=weight
                    else:
                        start=j;delta=n-g;ccw_certain+=weight
                    lb=low[start+delta]-low[start+1]
                    ub=high[start+delta+1]-high[start]
                    dl=delta-1;du=delta+1
                raw_lo+=weight*lb;raw_hi+=weight*ub
                dist_lo+=weight*dl;dist_hi+=weight*du
        mass_den=den**2
        assert mass_sum==count*mass_den
        assert F(cw_certain,mass_den)<=riders[0]<=count-F(ccw_certain,mass_den)
        assert F(ccw_certain,mass_den)<=riders[1]<=count-F(cw_certain,mass_den)
        assert dx*dist_lo/mass_den<=total_km<=dx*dist_hi/mass_den
        path=[base*total_km+F(z,mass_den*unit) for z in (raw_lo,raw_hi)]
        Hinv=sum(1/z for z in H)
        speed=par["speed_kmh"];dwell=par["dwell_hours"];mu=par["dollars_per_user_hour"]
        fixed=lambda x:(x,x)
        parts={"UT_a":walk,"UT_w":fixed(sum(x*y for x,y in zip(riders,H))/2),
               "UT_v":[total_km/speed+dwell*z for z in path],"UT_t":fixed(F(0)),
               "AC_K":fixed(par["dollars_per_vehicle_km"]*L*Hinv/mu),
               "AC_H":[par["dollars_per_vehicle_hour"]*Hinv*(L/speed+dwell*z)/mu for z in inv],
               "AC_I":fixed(2*par["dollars_per_line_km_hour"]*L/mu),
               "AC_S":[par["dollars_per_stop_hour"]*z/mu for z in inv]}
        bounds=tuple(sum(p[k] for p in parts.values()) for k in (0,1))
        return bounds,parts
    cc=design["spacing_controls_mm"];ms=design["headway_ms"]
    assert len(cc)==16 and all(type(x) is int and x>0 for x in cc)
    assert len(ms)==2 and all(type(x) is int and x>0 for x in ms)
    assert design["m"]==[1,1] and design["T"]==1
    assert design["periodic_interpolation"]=="Adjacent equal-chainage knots, cubic smoothstep 3u^2-2u^3, zero endpoint derivative."
    controls=[F(x,10**6) for x in cc];H=[F(x,3600000) for x in ms]
    assert min(H)>=par["min_headway_hours"]
    capacity=[h*q for h,q in zip(H,riders)];assert max(capacity)<=par["capacity"]
    bounds=None
    for n in (512,1024,4096):
        updated,parts=evaluate(controls,H,n)
        if bounds is not None:
            assert updated[0]>=bounds[0] and updated[1]<=bounds[1]
        bounds=updated
    return design,math.nextafter(float(bounds[1]),math.inf)

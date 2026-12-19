"""P0527 registered large-instance feasibility checks."""

from fractions import Fraction as F
from math import isqrt
from zipfile import ZipFile
from stockprice_receipt import vector

def exp_interval(x):
    # Alternating Taylor remainder is signed for exp(-x), x positive, even before
    # the individual magnitudes decrease. Round to a common denominator to sum.
    total=term=F(1)
    for i in range(1,15):
        term*=-x/i;total+=term
    unit=10**15
    return ((total-term)*unit).__floor__(),(total*unit).__ceil__()

def verify(folder,dual_hub,policy_hub):
    import json
    d=json.loads((folder/'instance.json').read_bytes());n=d['stations'];L=16384
    if (d['speed'],d['server_count'],d['arrival_rate'],d['service_times'],d['service_probabilities'])!=(1,1,'1/4',['1/2','3/2'],['1/2','1/2']):
        raise ValueError('Unsupported stochastic primitives')
    with ZipFile(folder/'data.npz') as z:
        x,y,w=(list(vector(z,k,'i','<i4')) for k in ('x','y','weight'))
        first,second=(vector(z,k,'h','<i2') for k in ('first','second'))
    pairs=n*(n-1)//2
    if (n!=len(w) or sorted(w)!=list(range(1,n+1)) or len(set(zip(x,y)))!=n
        or not all(0<=v<=L for v in [*x,*y,*dual_hub,*policy_hub])
        or len(first)!=pairs or len(second)!=pairs):raise ValueError('Invalid site data')
    Q=10**7;den=Q*L;W=sum(w);rho=F(1,4);unit=2**20
    lows=[];highs=[];gnum=0;gx=0;gy=0;second_moment=0;elo=0;ehi=0
    hx,hy=policy_hub;cx,cy=dual_hub
    for i in range(n):
        sx=x[i]-hx;sy=y[i]-hy;sq=sx*sx+sy*sy
        a=isqrt(sq*Q**2);b=a+(a*a!=sq*Q**2);lows.append(a);highs.append(b)
        elo+=w[i]*exp_interval(F(b,2*den))[0]
        ehi+=w[i]*exp_interval(F(a,2*den))[1]
        second_moment+=w[i]*sq
        dx=x[i]-cx;dy=y[i]-cy;q=(dx*dx+dy*dy)*4096
        h=isqrt(q);h=max(1,h+(h*h!=q))
        u=(1 if dx>0 else -1)*(abs(dx)*64*unit//h)
        v=(1 if dy>0 else -1)*(abs(dy)*64*unit//h)
        if u*u+v*v>unit**2:raise ValueError('Invalid median dual')
        gnum+=w[i]*(u*x[i]+v*y[i]);gx+=w[i]*u;gy+=w[i]*v
    erlo=F(sum(a*b for a,b in zip(w,lows)),W*den)
    erhi=F(sum(a*b for a,b in zip(w,highs)),W*den)
    er2=F(second_moment,W*L**2);dlo=0;dhi=0
    # Evaluate the conditional saving directly for all physically different
    # pairs, including equality at the same service site. Orientation averaged
    # saving is 2*max(r_i,r_j)-d_ij by exchangeability of two iid arrivals.
    gainlo=sum(2*w[i]**2*lows[i] for i in range(n));gainhi=sum(2*w[i]**2*highs[i] for i in range(n))
    at=0
    for i in range(n):
        wi=w[i];xi=x[i];yi=y[i];ri=lows[i];si=highs[i]
        for j in range(i+1,n):
            if first[at]!=i or second[at]!=j:raise ValueError('Missing or duplicated real dispatch row')
            q=((x[j]-xi)**2+(y[j]-yi)**2)*Q**2
            dl=isqrt(q);dh=dl+(dl*dl!=q);mass=2*wi*w[j]
            dlo+=mass*dl;dhi+=mass*dh
            gainlo+=mass*(2*max(ri,lows[j])-dh)
            gainhi+=mass*(2*max(si,highs[j])-dl)
            at+=1
    er2s=F(5,4);slo=sum(exp_interval(q)[0] for q in (F(1,8),F(3,8)))
    shi=sum(exp_interval(q)[1] for q in (F(1,8),F(3,8)))
    bl=F(elo*slo,2*W*10**30);bh=F(ehi*shi,2*W*10**30)
    rl=(1+2*erlo)/4;rh=(1+2*erhi)/4
    if not 0<rl<=rh<1:raise ValueError('Unstable virtual queue')
    pl=max(F(0),1-(1-rl)/bl);ph=min(F(1),1-(1-rh)/bh)
    if pl>ph:raise ValueError('Inconsistent eligibility')
    gl=max(F(0),F(gainlo,W*W*den));gh=F(gainhi,W*W*den)
    fc_lo=1+erlo+(er2s+4*erlo+4*er2)/(8*(1-rl))
    fc_hi=1+erhi+(er2s+4*erhi+4*er2)/(8*(1-rh))
    policylo=fc_lo-ph*gh/2;policyhi=fc_hi-pl*gl/2
    median=max(F(0),F(gnum-L*(max(0,gx)+max(0,gy)),W*L*unit))
    universal=1+F(5,32)+rho*F(dlo,W*W*den)+(1-rho)*median
    R=2**36;lower=(R*universal).__floor__();upper=(R*policyhi).__ceil__();wlo=(R*policylo).__floor__()
    if not (0<=lower<=upper and wlo<=upper and upper-wlo<=4096):raise ValueError('Invalid continuous-cost enclosure')
    return dict(passed=True,variables=2*pairs,constraints=pairs,independent_dispatch_directions=pairs,
                lower_ticks=lower,upper_ticks=upper,policy_cost_lower_ticks=wlo,scale=R,
                global_optimum_proved=lower==upper,policy_hub=list(policy_hub),dual_hub=list(dual_hub),
                pair_eligibility_lower=float(pl),mean_pair_saving_lower=float(gl),fixed_triples_lower=5,
                virtual_load_upper=float(rh),estimator='Analytic stationary queue transform with rational outward bounds; random initial parity. No simulation.',
                policy='At the virtual FCFS dispatch time of a pair leader serve the two earliest customers on one trip, nearer first, if both are present. Otherwise serve the leader without waiting for the follower. Return to the virtual hub and synchronize service epochs. A random initial parity makes the customer-index limiting mean well defined.')

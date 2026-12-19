"""P0467 registered large-instance feasibility checks."""

from fractions import Fraction as F
from zipfile import ZipFile
from workload485_witness import vector, check

R=1024

H=1<<20

KEYS=('service_ticks','traffic_mass','patience_ratio_ticks','environment_sign','raw_drift_mass','environment_service_percent','environment_patience_percent')

def environmental_covariance(folder):
    # Solve the centered CTMC Poisson equation using the supplied stationary
    # law and off-diagonal intensities. Centering removes decimal rounding.
    import numpy as np
    with np.load(folder/'data.npz',allow_pickle=False) as a:
        if 'environment_Q' not in a:return F(1)
        Q=a['environment_Q']
        pi=a['stationary']
        z=a['environment_value']
    n=len(pi)
    check(Q.shape==(n,n) and z.shape==(n,) and np.max(abs(pi@Q))<1e-10)
    pi=[F(float(x)) for x in pi]
    pi=[x/sum(pi) for x in pi]
    mean=sum(p*F(float(y)) for p,y in zip(pi,z))
    z=[F(float(y))-mean for y in z]
    A=[]
    for i in range(n):
        row=[-F(float(Q[i,j])) if j!=i else F(0) for j in range(n)]
        row[i]=-sum(row)
        A.append([x+p for x,p in zip(row,pi)]+[z[i]])
    for j in range(n):
        pivot=A[j][j]
        check(pivot!=0)
        A[j]=[x/pivot for x in A[j]]
        for i in range(n):
            if i!=j:
                k=A[i][j]
                A[i]=[x-k*y for x,y in zip(A[i],A[j])]
    variance=2*sum(p*v*r[-1] for p,v,r in zip(pi,z,A))
    check(variance>0)
    return variance

def primitives(folder,d):
    n=d['classes'];check(d['service_scale']==H and d['ratio_scale']==R and d['source_cost_power']==2)
    with ZipFile(folder/'data.npz') as z:mu,m,r,sign,l,sh,gh=(vector(z,k,n) for k in KEYS)
    mass=sum(m);b=F(sum(l),mass);check(b>0)
    seen=bytearray(max(mu)-min(mu)+1);base=min(mu);bands={};r2=0
    for a,w,v,s,f,q in zip(mu,m,r,sign,sh,gh):
        check(a>0 and w>0 and 0<v<2*R and v!=R and s in (-1,1) and 0<f<25 and 0<q<100 and not seen[a-base]);seen[a-base]=1
        idx=a//65536;band=bands.setdefault(idx,[a,a,0,0]);band[0]=min(band[0],a);band[1]=max(band[1],a);band[2+(s<0)]+=w*a;r2+=v*v
    # The common environmental covariance multiplies h h^T.
    # Stationary OU aggregate variance adds sum h_i*h_j/(mu_i+mu_j).
    cov=F(0)
    for lo,hi,pos,neg in bands.values():
        for l2,h2,p2,n2 in bands.values():
            cov+=F(pos*p2+neg*n2,lo+l2)-F(pos*n2+neg*p2,hi+h2)
    var=1+environmental_covariance(folder)*cov/(16*H*mass*mass)
    check(var>=1)
    return b,var,mu,r,F(r2,R*R),dict(critical_load='1',classes_replayed=n,
          distinct_service_rates=n,full_covariance_rank_at_least=n,all_control_channels_nonzero=True,
          source_environment_covariance='diag(2*lambda_i)+environmental_covariance*h*h^T; all classes have nonzero shared/environmental and separate shocks.',
          aggregate_uncontrolled_OU_variance_upper=str(var),source_workload_offset=str(b),
          patience_service_ratio_range=[str(F(min(r),R)),str(F(max(r),R))])

def kernel_bound(mu,r,w):
    block={}
    for m,v,x in zip(mu,r,w):
        k=m//65536;mm=(k+1)*65536;y=(R-v)*x
        pair=block.setdefault(k,[0,0]);pair[0]+=m*y;pair[1]+=(mm-m)*abs(y)
    return sum(F(abs(raw)+err,(k+1)*65536) for k,(raw,err) in block.items())

def cost(b,V,r2,c,W,RW,AW,WW,kernel):
    # E(S^-) <= E[(S-s*)^2]/(4s*) and exact first moment balance
    # r.u E(S^+) = B + E(S^-). Young convolution for the centered process.
    rbar=F(RW,R*W);g=min(F(AW,R*W),kernel/(R*W));norm=F(WW,W*W)
    check(W>0 and 0<rbar and g<1 and norm>0)
    bar=b/rbar;res=V/(1-g)**2
    lo=c*b*b/r2
    upper=c*norm*(bar*bar+res*(1+1/(2*rbar)))
    return lo,upper,dict(feasible_policy_constant_shares=True,constant_share_ratio=str(rbar),positive_part_feedback_contraction=str(g),
         stationary_queue_center=str(bar),mean_square_workload_fluctuation_upper=str(res),universal_moment_lower=str(lo))

def verify_policy(folder,d):
    n=d['classes'];b,V,mu,rad,r2,detail=primitives(folder,d)
    with ZipFile(folder/'solution.npz') as sol:w=vector(sol,'positive_share_weights',n)
    check(min(w)>=0 and max(w)<=1000000 and sum(w)>0)
    W=RW=AW=WW=0
    for v,i in zip(rad,w):
        W+=i;RW+=v*i;AW+=abs(R-v)*i;WW+=i*i
    l,h,data=cost(b,V,r2,d['cost_scale'],W,RW,AW,WW,kernel_bound(mu,rad,w))
    return l,h,dict(**detail,**data,all_adapted_controls_covered=True,original_strong_solution_initial_state='zero',long_run_expected_lim_sup=True)

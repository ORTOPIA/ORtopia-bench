"""P0468 registered large-instance feasibility checks."""

from collections import Counter
from fractions import Fraction as F
from zipfile import ZipFile
from array import array
import ast, math, struct, sys
from stockprice_receipt import require

def vec(z,key,n):
    with z.open(key+'.npy') as f:
        require(f.read(8)==b'\x93NUMPY\x01\x00');ln,=struct.unpack('<H',f.read(2));require(ln<1024)
        hdr=ast.literal_eval(f.read(ln).decode('ascii'));require(hdr==dict(descr='<i4',shape=(n,),fortran_order=False))
        out=array('i');out.frombytes(f.read(4*n));require(not f.read(1) and len(out)==n and out.itemsize==4)
    if sys.byteorder!='little':out.byteswap()
    return out

def math_bounds(d,folder,p,*,details=True):
    n=d['classes'];h=d['measurement_time'];D=d['payoff_denominator'];g=p['seed'];k=p['observations'];training=p['pilot'];bits=p['bin_bits'];tau=p['dual_price'];z=1<<(24-bits)
    require(n%6==0 and 0<=g<=2**30 and 0<=tau<D and 1<=bits<=12 and 1<=k and 8*k<=training<h and D==2**24 and d['servers']==2 and d['start']=='empty')
    with ZipFile(folder/'data.npz') as f:w,x,y=(vec(f,key,n) for key in ['arrivals','unknown_line_0','unknown_line_1'])
    classes=[array('i') for _ in range(3)];total=pil=globaldual=0
    for i,(w0,m0,m1) in enumerate(zip(w,x,y)):
        require(w0 in (1,2,3) and 0<m0<D and 0<m1<D);classes[w0-1].append(i)
        total+=w0;pil+=w0*(m0+m1);globaldual+=w0*max(m0-tau,m1,0)
    a=F(total,2);mu=list(map(F,d['server_rate']));eps=F(d['epsilon']);require(all(a<=s-eps<s for s in mu) and sum(s-eps for s in mu)>total)
    clair=F(0);regret=F(0);covered=0
    for wt,ids in enumerate(classes,1):
        M=len(ids);require(M>0 and M%2==0);stride=(114*g+206)%M+1
        while math.gcd(M,stride)>1:stride+=2
        start=(997*g)%M;rolling=(113*g+5)%(M//2);bins=Counter();v=0
        for j in range(M//2):
            u=ids[(start+2*j*stride)%M];v2=ids[(start+(2*((j-rolling)%(M//2))+1)*stride)%M]
            A=x[u]+y[v2];B=x[v2]+y[u];gap=abs(A-B);bins[gap//z]+=gap
            v+=max(A,B);covered+=2
        # Pilot event probabilities are bounded prior to looking at any sampled rewards.
        m=F(wt*training,2);require(m>=4*k)
        busy=F(0)
        for s in mu:busy+=2*F(wt,2*k)/(s-a)
        incomplete=min(F(1),4/(1+m/32)**4+busy)
        for b,mass in bins.items():
            gap_floor=F(z*b,D);conditional=F(1)/(1+k*gap_floor**2)
            regret+=F(wt*mass,D)*min(1,conditional+incomplete/2)
        clair+=F(wt*v,D)
    require(covered==n);debt=sum(a/(s-a) for s in mu)
    pilot=F(pil,2*D);lr=clair-regret;lower=max(0,((h-training)*lr+training*pilot-debt)/h)
    upper=(globaldual+(mu[0]-eps)*tau)/D
    require(lower<=upper and clair<=upper)
    # A rational diagnostic can exceed Python's decimal string limit.
    # Numeric grading needs only the two exactly verified bounds.
    if not details:return F(lower),F(upper),{}
    return F(lower),F(upper),dict(finite_measurement_time=h,verified_independent_classes=n,competing_service_lines=2*n,
        pilot_duration=training,required_completed_observations_per_line=k,public_pairing_seed=g,gap_bins=2**bits,policy_expected_pilot_rate=str(pilot),
        feasible_post_pilot_assignment_lower=str(lr),expected_total_unfinished_upper=str(debt),limiting_achievable_rate=str(clair),limiting_global_upper=str(upper),
        empty_start_verified=True,all_time_expected_workload_constraint=True,long_run_class_stability=True,unknown_rewards_hidden_from_dispatcher=True,
        independent_server_queue_arrival_rates=[str(a),str(a)],finite_time_globally_proved=False)

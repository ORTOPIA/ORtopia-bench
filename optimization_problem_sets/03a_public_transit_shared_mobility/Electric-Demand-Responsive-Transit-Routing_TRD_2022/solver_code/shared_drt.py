"""Shared-depot electric DRT on a radial street network, in the original variables."""
import base64
import math
import os
import random
import time
import zlib
import numpy as np


def drt_layout(d):
    k,i,p,n,j=d["K"],d["I_max"],d["P"],d["N_num"],d["D_num"]
    return dict(V=(k,),U=(k,i),Z=(k,i,p),Y=(k,i,j),X=(k,i,n,n),h=(k,i),
                A_n=(k,i,n),C=(k,i),W=(k,i),L=(k,i,n,n),e=(k,i),tau=(k,i),
                F=(k,i,p),mu=(p,),SOC_DEP=(k,i+1),SOC_ARR=(k,i+1))


def drt_pack(values):
    compressor=zlib.compressobj(6)
    blocks=[compressor.compress(np.ascontiguousarray(a,dtype="<f8").tobytes()) for a in values.values()]
    return base64.b64encode(b"".join([*blocks,compressor.flush()])).decode("ascii")


def drt_unpack(d,packed):
    sizes=drt_layout(d)
    length=8*sum(math.prod(shape) for shape in sizes.values())
    if not isinstance(packed,str) or len(packed)>2*length+1024:
        raise ValueError("Invalid compressed electric DRT assignment")
    dec=zlib.decompressobj()
    try:buf=dec.decompress(base64.b64decode(packed,validate=True),length+1)
    except (ValueError,zlib.error) as exc:raise ValueError("Invalid compressed electric DRT assignment") from exc
    if len(buf)!=length or not dec.eof or dec.unused_data or dec.unconsumed_tail:
        raise ValueError("Incomplete electric DRT coordinates or trailing data")
    a=np.frombuffer(buf,dtype="<f8")
    if not np.isfinite(a).all():raise ValueError("Nonfinite DRT coordinate")
    start=0;ans={}
    for key,shape in sizes.items():
        count=math.prod(shape);ans[key]=a[start:start+count].reshape(shape);start+=count
    return ans


def drt_instance(raw,buses,seed):
    if buses<2:raise ValueError("At least two shared-depot electric buses required")
    r=random.Random(seed);q=3*buses
    data=dict(raw)
    data.update(drt_corridor_layout="shared-depot-radial-pickups-f64-v1",K=buses,I_max=2,P=q,H=q,
                N_num=q+1,D_num=1,scale="large",depot_locations=[0]*buses,sigma_kd=[[1] for _ in range(buses)],
                phi_d=[1],u_p=[0]*q,charging_stations=[dict(id="CS0",x=0,y=0,charging_rate=raw["theta"])],pi_max=1,time_limit_per_branch=3600)
    for key in ("lambda_0","lambda_1","lambda_2","lambda_3","lambda_4"):data[key]*=r.uniform(.8,1.2)
    stops=[]
    for branch in range(buses):
        group=[1,1,2];r.shuffle(group);distance=0
        for seats in group:
            distance+=r.randrange(3,16)
            stops.append((branch,distance/4,seats))
    r.shuffle(stops)
    branches,positions,seats=map(list,zip(*stops))
    tt=np.empty((q+1,q+1));tt[0,0]=0.;tt[0,1:]=tt[1:,0]=positions
    pos=np.array(positions);br=np.array(branches)
    tt[1:,1:]=np.where(br[:,None]==br[None,:],abs(pos[:,None]-pos[None,:]),pos[:,None]+pos[None,:])
    data.update(pickup_branch=branches,pickup_distance=positions,t_nn=tt.tolist(),s_p=seats,b_p=positions,
                theta_cap=max(sum(x[2] for x in stops if x[0]==j) for j in range(buses)),
                M=max(10000,raw["M"]),T_max=max(150,raw["T_max"]),P_i={str(i):list(range(q)) for i in range(2)})
    data["template_repair_history"]=data.pop("repair_provenance",{})
    data["large_generation"]=dict(seed=seed,road_metric="One common depot; same-spoke distances are absolute differences, cross-spoke distances run via the depot.",
        capacity="Maximum assigned seat load in the feasible seed plan",primal_format="zlib, base64, little-endian float64 in C order; V[K], U[KI], Z[KIP], Y[KID], X[KINN], h[KI], A_n[KIN], C[KI], W[KI], L[KINN], e[KI], tau[KI], F[KIP], mu[P], SOC_DEP[K,I+1], SOC_ARR[K,I+1].")
    return data


def drt_reference(d,assignments=None):
    v={key:np.zeros(shape) for key,shape in drt_layout(d).items()}
    s=np.array(d["s_p"]);t=np.array(d["t_nn"]);up=d["epsilon_up"];bat=d["B_cap"]
    v["SOC_DEP"][:]=up;v["SOC_ARR"][:]=up;v["V"][:]=1;v["U"][:,1]=1;v["Y"][:,:,0]=1
    v["h"][:]=1
    for k in range(d["K"]):
        ids=(sorted((p for p,b in enumerate(d["pickup_branch"]) if b==k),key=d["pickup_distance"].__getitem__)
             if assignments is None else list(assignments[k]))
        nodes=[0,*[p+1 for p in ids],0]
        load=duration=energy=0.
        for a,b in zip(nodes,nodes[1:]):
            v["X"][k,1,a,b]=1;v["L"][k,1,a,b]=load
            dt=t[a,b];duration+=dt
            energy+=dt*(d["alpha"]*(d["omega_prime"]+d["omega"]*load)+d["beta"])
            v["A_n"][k,1,b]=duration
            if b:load+=s[b-1]
        v["Z"][k,1,ids]=1;v["mu"][ids]=np.arange(len(ids))
        v["F"][k,1,ids]=abs(v["A_n"][k,1,np.array(ids)+1]-np.array(d["b_p"])[ids])
        v["tau"][k,1]=duration;v["e"][k,1]=energy
        v["SOC_ARR"][k,1]=v["SOC_DEP"][k,2]=up-energy/bat
        v["h"][k,1]=int(energy/d["theta"]<=1)
    return v


def drt_audit(d,v,obj=None,factor=1):
    k,ni,p,j,n=d["K"],d["I_max"],d["P"],d["D_num"],d["N_num"]
    if j!=1 or ni!=2 or p!=n-1 or d["H"]!=p:raise ValueError("Unsupported shared-depot input topology")
    s=np.array(d["s_p"]);b=np.array(d["b_p"]);t=np.array(d["t_nn"]);dest=np.array(d["u_p"])
    big=d["M"];up=d["epsilon_up"];lo=d["epsilon_lo"];bat=d["B_cap"];rate=d["theta"]
    V,U,Z,Y,X,h,A,C,W,L,e,tau,F,mu,sd,sa=(v[key] for key in drt_layout(d))
    worst=0.;rows=0;worst_group=None
    def check(label,z,sense="le",row=True):
        nonlocal worst,rows,worst_group
        a=np.asarray(z)
        if row:rows+=a.size
        if sense=="eq":a=np.abs(a)
        maximum=float(np.max(a,initial=0.))
        if maximum>worst:worst=maximum;worst_group=label
    for name,val in v.items():check(name+" lower bound",-val,row=False)
    for name in ("V","U","Z","Y","X","h"):
        val=v[name];check(name+" binary upper",val-1,row=False);check(name+" integrality",val-np.rint(val),"eq",False)
    for val in (sd,sa):check("SOC domain",val-1,row=False)
    check("eq2",Y[:,0,:]-np.array(d["sigma_kd"]),"eq");check("eq3",C[:,0],"eq");check("eq4",A[:,0,:j],"eq")
    check("eq5",U[:,1]-V);check("eq6",Z[:,1]-U[:,1,None]);check("eq7",Y[:,1].sum(1)-U[:,1])
    check("eq8",A[:,:,j:]-big*Z);check("eq9",A[:,:,:j]-big*Y);check("eq10",Z[:,1].sum(0)-1,"eq")
    check("eq11",Z[:,1]@s-d["theta_cap"]);depot_index=Y[:,1]@np.arange(j)
    check("eq12",dest-depot_index[:,None]-big*(1-Z[:,1]));check("eq13",depot_index[:,None]-dest-big*(1-Z[:,1]))
    step=A[:,0,0]+W[:,0]+C[:,0]+tau[:,1]-A[:,1,0];slack=big*(2-Y[:,0,0]-Y[:,1,0])
    check("eq14",-step-slack);check("eq15",step-slack);check("eq16",A[:,1,0]-A[:,0,0]-d["T_max"])
    check("eq17",sd[:,1]-up,"eq")
    for label,val in (("eq18",sd[:,:ni]),("eq19",sa[:,:ni])):
        check(label+" low",lo-val);check(label+" high",val-up)
    check("eq20",C-d["phi_d"][0]*big)
    left=(up-sa[:,1])*bat/rate-C[:,1]
    check("eq21",left-h[:,1]-big*(1-h[:,1]));check("eq22",1-h[:,1]-left);check("eq23",W[:,1]-h[:,1]*big)
    check("eq24",(sa[:,:ni]-sd[:,:ni])*bat+e,"eq");check("eq25",(sd[:,1:]-sa[:,:ni])*bat-rate*C,"eq")
    nonself=~np.eye(p,dtype=bool)
    for bus in range(k):
        for i in range(ni):
            x=X[bus,i];l=L[bus,i];a=A[bus,i];z=Z[bus,i];y=Y[bus,i,0]
            if i:
                check("eq26",x[:,j:]-z[None,:]);check("eq27",x[j:,:]-z[:,None])
                slack=big*(1-U[bus,i]);out=x[0,j:].sum()-Y[bus,i-1,0];incoming=x[j:,0].sum()-y
                check("eq28",-out-slack);check("eq29",out-slack);check("eq30",-incoming-slack);check("eq31",incoming-slack)
                check("eq32",x[:,j:].sum(0)-z,"eq")
                check("eq33",(mu[:,None]-mu[None,:]+(p+2)*x[j:,j:]-(p+1))[nonself])
                check("eq34",x[:,j:].sum(0)-x[j:,:].sum(1),"eq")
                span=a[j:]-(A[bus,i-1,0]+C[bus,i-1]+W[bus,i-1])-t[0,j:]
                check("eq35",-span-big*(1-x[0,j:]));check("eq36",span-big*(1-x[0,j:]))
            span=a[None,j:]-a[j:,None]-t[j:,j:]
            check("eq37",(-span-big*(1-x[j:,j:]))[nonself]);check("eq38",(span-big*(1-x[j:,j:]))[nonself])
            span=a[0]-a[j:]-t[j:,0]
            check("eq39",-span-big*(1-x[j:,0]));check("eq40",span-big*(1-x[j:,0]))
            check("eq41",tau[bus,i]-(t*x).sum()+t[0,0]*x[0,0],"eq");check("eq42",l[0,j:],"eq");check("eq43",l-big*x)
            check("eq44",l[:,j:].sum(0)+s*x[:,j:].sum(0)-l[j:,:].sum(1),"eq")
            energy=(d["alpha"]*d["omega_prime"]+d["beta"])*((t*x).sum()-t[0,0]*x[0,0])
            energy+=d["alpha"]*d["omega"]*(t[j:,:]*l[j:,:]).sum()
            check("eq45",e[bus,i]-energy,"eq")
            check("eq49",a[j:]-b*z-F[bus,i]);check("eq50",b*z-a[j:]-F[bus,i])
            if i:check("nonservice",np.diag(x),"eq")
            else:check("initial X",x,"eq")
    check("initial U",U[:,0],"eq");check("initial Z",Z[:,0],"eq")
    check("terminal low",lo-sd[:,ni]);check("terminal high",sd[:,ni]-up)
    actual=float(d["lambda_0"]*V.sum()+factor*d["lambda_1"]*U.sum()+d["lambda_2"]*(s*F).sum()+
          d["lambda_3"]*np.einsum("kian,an->",X,t)+d["lambda_4"]*C.sum())
    actual_absolute_penalty=float((s*abs(A[:,:,j:]-b*Z)).sum())
    check("source absolute pickup deviation",d["lambda_2"]*((s*F).sum()-actual_absolute_penalty),"eq",False)
    if obj is not None:check("reported objective",actual-float(obj),"eq",False)
    # At most two real seats per request and four seats per bus. Every ordered
    # pair can occur in a feasible matching; remaining one/two-seat groups fill
    # the other vehicles. Any vehicle can take that route from the common hub.
    return dict(passed=worst<=1e-5,max_violation=worst,worst_group=worst_group,variables=sum(z.size for z in v.values()),
                service_passenger_arc_variables=k*p*(p-1),constraints=int(rows),objective_recomputed=actual,
                method="all native electric DRT rows, original bounds, integrality, both depot boundaries and objective")


def drt_check(d,candidate):
    try:
        values=drt_unpack(d,candidate["drt_primal"]);obj=candidate.get("objective",candidate.get("objective_value"))
        if obj is None or not math.isfinite(obj):raise ValueError("Missing finite objective")
        return drt_audit(d,values,obj)
    except (ValueError,KeyError,TypeError,OverflowError) as exc:
        return dict(passed=False,error=str(exc))

def drt_lower(d,limit):
    """Solve a relaxation on every original service arc; certify the projected lower bound."""
    import gurobipy as gp
    from scipy import sparse
    k,p,n=d["K"],d["P"],d["N_num"];tt=np.array(d["t_nn"]);seats=sum(d["s_p"])
    pos=np.array(d["pickup_distance"]);branch=np.array(d["pickup_branch"])
    if any(d["lambda_"+str(j)]<0 for j in range(5)):raise ValueError("Nonnegative costs required")
    street=np.where(branch[:,None]==branch[None,:],abs(pos[:,None]-pos[None,:]),pos[:,None]+pos[None,:])
    if np.any(pos<=0) or not np.array_equal(tt[1:,1:],street) or not np.array_equal(tt[0,1:],pos) or not np.array_equal(tt[1:,0],pos):
        raise ValueError("Invalid street-distance certificate")
    # Every trip starts and returns to the hub. For each street edge leading
    # to at least one request, total inbound and outbound crossings are >=1.
    distance=2*sum(float(pos[branch==b].max()) for b in np.unique(branch))
    required=math.ceil(seats/d["theta_cap"])
    if required!=k:raise ValueError("The inverse-calibrated seats must require the full available fleet")
    a,b=np.nonzero(~np.eye(n,dtype=bool));edges=len(a);size=k*edges
    cols=np.arange(size,dtype=np.int32);vehicle=cols//edges;dest=np.tile(b,k);origin=np.tile(a,k)
    costs=np.tile(tt[a,b],k)
    # One incoming arc per requested pickup over the fleet, one departure per
    # bus when aggregate demand requires every vehicle, and the street cuts
    # summed with their true edge lengths. These follow from the original rows.
    passenger=dest>0;dep=origin==0
    rows=np.r_[dest[passenger]-1,p+vehicle[dep],np.full(size,p+k)]
    columns=np.r_[cols[passenger],cols[dep],cols]
    coeff=np.r_[np.ones(passenger.sum()+dep.sum()),costs]
    mat=sparse.csc_matrix((coeff,(rows,columns)),shape=(p+k+1,size))
    del coeff,columns,rows,passenger,dep
    offset=required*(d["lambda_0"]+d["lambda_1"])
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0);env.setParam("Threads",1);env.setParam("TimeLimit",max(.01,limit))
        if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
        env.start()
        with gp.loadModel(env=env,numvars=size,numconstrs=p+k+1,objcon=offset,obj=d["lambda_3"]*costs,
              ub=np.ones(size),sense=["="]*(p+k)+[">"],rhs=np.r_[np.ones(p+k),distance],
              constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat;model.optimize()
            if model.Status!=2:raise RuntimeError("Electric DRT relaxation failed: "+str(model.Status))
            check=offset+d["lambda_3"]*distance
            if not math.isclose(model.ObjVal,check,rel_tol=1e-9,abs_tol=1e-5):
                raise RuntimeError("Street-cut bound and native LP disagree")
            return model.ObjVal,dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
               raw_status=model.Status,runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,
               model="service-arc relaxation with request coverage, required fleet and mandatory street crossings",
               street_crossing_lower_bound=distance,minimum_dispatches=required)


def drt_solve(d,limit=3600):
    begin=time.monotonic()
    v=drt_reference(d);before=drt_audit(d,v)
    if not before["passed"]:raise ValueError(before)
    # The original generator sets seats to the witness trip's peak. Verify that
    # a one-seat challenge excludes the witness, and original capacity is tight.
    peak=int((v["Z"]@np.array(d["s_p"])).max());cal=dict(d,theta_cap=peak-1)
    if peak!=d["theta_cap"] or drt_audit(cal,v)["passed"]:raise ValueError("Original seat calibration failed")
    obj=before["objective_recomputed"];lower,stats=drt_lower(d,limit-(time.monotonic()-begin))
    if abs(obj-lower)>1e-5:raise ValueError("The original full-route primal and independent LP bound disagree")
    # The alternative printed (48) charges D_num times lambda_1. With one
    # shared depot both printed objectives coincide; verify both explicitly.
    alt=drt_audit(d,v,obj,factor=d["D_num"])
    if not alt["passed"]:raise ValueError(alt)
    return dict(status="optimal",objective=obj,drt_primal=drt_pack(v),dispatch_factor=1,
             alternate_printed_objective_48=alt["objective_recomputed"],validation=before,best_bound=lower,mip_gap=0,
             configured_time_limit_seconds=limit,solver_metadata=stats,
             inverse_calibration=dict(tight_seats=peak,challenge_seats=peak-1,challenge_rejected=True),
             optimality_certificate="Every street segment leading to a mandatory stop must be traversed in both directions. Total demand forces all available vehicles and one dispatch each. Positive costs, zero tardiness and zero charging attain the native LP lower bound.")

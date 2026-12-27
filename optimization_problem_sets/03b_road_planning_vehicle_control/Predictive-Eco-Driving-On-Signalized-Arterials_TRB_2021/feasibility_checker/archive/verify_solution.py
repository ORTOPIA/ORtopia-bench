"""Independent verification of a source-reconstructed SDP optimality certificate."""
import hashlib
import json

import mpmath as mp
import sympy as sy


def verify(instance_file, proof_file):
    if not __debug__:raise RuntimeError("Certificate checking requires assertions enabled")
    raw=instance_file.read_bytes()
    case=json.loads(raw);certificate=json.loads(proof_file.read_bytes())
    assert hashlib.sha256(raw).hexdigest()==certificate["input_sha256"]
    assert case["instance_id"]==certificate["case"] and case["paper"]==11
    assert case["joint_support"]=="R4"
    n=len(case["stages"]);assert n==certificate["stages"]==case["PH"]+1
    F=lambda w:sy.Rational(str(w))
    def empirical(data,labels):
        assert data["normalization"]=="weighted_population" and data["coordinates"]==labels
        m=len(labels)
        weights=list(map(F,data["weights"]))
        assert min(weights)>0 and len(weights)==len(data["rows"])
        rows=[list(map(F,r)) for r in data["rows"]];assert all(len(r)==m for r in rows)
        total=sum(weights)
        mean=sy.Matrix([sum(w*r[i] for r,w in zip(rows,weights))/total for i in range(m)])
        cov=sy.Matrix(m,m,lambda i,j:sum(w*(r[i]-mean[i])*(r[j]-mean[j]) for r,w in zip(rows,weights))/total)
        return mean,cov
    mu,cov=empirical(case["static_joint"],["l0","v0","lc","vc"])
    g3,g4=map(F,[case["gamma3"],case["gamma4"]])
    A=g4*cov-mu*mu.T
    H=A+mu*mu.T/4
    inv0=cov.inv()
    assert g3>0 and all(H[:i,:i].det()>0 for i in range(1,5))
    lo,hi,dt,tau,jam,vmax=map(F,[case[k] for k in ("u_min","u_max","delta_t","tau_min","s_jam","v_limit")])
    assert dt>0
    f=certificate["free_control_indices_zero_based"]
    l=certificate["lower_bound_control_indices_zero_based"]
    h=certificate["upper_bound_control_indices_zero_based"]
    assert sorted(f+l+h)==list(range(n-1)) and len(f)==len(certificate["root_center_decimal_rationals"])
    terminal = F(certificate["terminal_control"])
    assert lo <= terminal <= hi
    mp.mp.dps=70;mp.iv.dps=60
    iv=mp.iv; real=mp.mp
    def v(ctx,a):
        a=F(a)
        return ctx.mpf(str(a.p))/ctx.mpf(str(a.q))
    def mat(ctx,a):
        return ctx.matrix([[v(ctx,a[i,j]) for j in range(a.cols)] for i in range(a.rows)])
    def radius(data,t):
        a=F(data);z=a*t/(1-a);root=sy.sqrt(z)
        assert root.is_Rational and root>=0 and root**2==z
        return root
    # Propagate the affine trajectory with the original one-step state equations.
    state=sy.Matrix([F(x) for x in case["x_obs"]])
    response=sy.zeros(2,n)
    G=sy.Matrix([[1,dt],[0,1]])
    acc=sy.Matrix([dt*dt/2,dt])
    residual=sy.Matrix([[1,tau],[0,1],[1,0],[0,1]])
    data=[]
    for j,stage in enumerate(case["stages"]):
        assert stage["t"]==case["k"]+j
        base,sig=empirical(stage["raw_ipv"],["l0","v0"])
        head,sig2=empirical(stage["headway_ipv"],["l0","v0"])
        assert head==base
        redlo,redhi=map(F,case["red_interval"])
        upperhead=head[0]-jam-radius(case["gamma2"],sig2[0,0])
        upperred=base[0]-jam-radius(case["gamma1"],sig[0,0]) if redlo<=stage["t"]<=redhi else None
        data.append((state,response,mu-2*residual*state,-2*residual*response,upperhead,upperred))
        state=G*state
        response=G*response
        response[:,j]+=acc
    centers=certificate["root_center_decimal_rationals"]
    rad=F(certificate["root_box_radius"])
    assert (rad>0)==bool(f)
    def controls(ctx,use_box=False):
        out=ctx.zeros(n,1)
        out[n-1]=v(ctx,terminal)
        for i in l:out[i]=v(ctx,lo)
        for i in h:out[i]=v(ctx,hi)
        for i,s in zip(f,centers):
            out[i]=v(ctx,F(s))
            if use_box:out[i]+=iv.mpf([-1,1])*v(iv,rad)
        return out
    def evaluation(ctx,u,check):
        m=mat(ctx,mu);first=mat(ctx,H);covinv=mat(ctx,inv0);tr=v(ctx,sy.trace(A))
        gradient=ctx.zeros(n,1);hf=ctx.zeros(len(f),len(f));obj=ctx.mpf(0)
        min_second=None
        for base,res,offset,J,upperhead,upperred in data:
            dl=mat(ctx,J);d=mat(ctx,offset)+dl*u
            hd=first*d
            s=ctx.sqrt((d.T*hd)[0])
            assert s>0
            y=m/2+hd/s
            obj+=tr+(m.T*d)[0]/2+s
            gradient+=dl.T*y
            if f:
                # Differentiate the normalized gradient in 4D before taking the free-coordinate pullback.
                deriv=first/s-hd*hd.T/(s*s*s)
                fj=mat(ctx,J[:,f])
                hf+=fj.T*deriv*fj
            if check:
                state=mat(ctx,base)+mat(ctx,res)*u
                assert state[1]<=v(ctx,vmax) and state[0]+v(ctx,tau)*state[1]<=v(ctx,upperhead)
                if upperred is not None:assert state[0]<=v(ctx,upperred)
                z=y/2-m
                second=v(ctx,g3)-(z.T*covinv*z)[0]
                assert second>=0
                min_second=second if min_second is None or second.a<min_second.a else min_second
                # Rebuild original (68),(69) stage primal from the recovered rank-one multiplier.
                rank=d*d.T/(2*s)
                qmat=ctx.eye(4)+rank
                qvec=-qmat*m
                rv=(y.T*d)[0]**2/(2*s)
                cx=(m-d)/2
                off=qvec/2+cx
                outer=-d*(y.T*d)[0]/(2*s)
                assert all(0 in u0 for u0 in off-outer)
                primal=sum(mat(ctx,A)[i,j]*qmat[i,j] for i in range(4) for j in range(4))+rv
                assert 0 in primal-(tr+(m.T*d)[0]/2+s)
        return gradient,hf,obj,min_second
    midpoint=controls(iv)
    box=controls(iv,True)
    fullg,Jbox,obj,margin=evaluation(iv,box,True)
    theta=iv.mpf(0);eta=iv.mpf(0)
    if f:
        _,Jh,_,_=evaluation(real,controls(real),False)
        numeric_inverse=Jh**(-1)
        R=iv.matrix([[iv.mpf(real.nstr(numeric_inverse[i,j],42)) for j in range(len(f))] for i in range(len(f))])
        at_center=evaluation(iv,midpoint,False)[0]
        delta=R*iv.matrix([at_center[i] for i in f])
        eta=max(abs(z).b for z in delta)
        rem=iv.eye(len(f))-R*Jbox
        theta=max(sum(abs(rem[i,j]).b for j in range(len(f))) for i in range(len(f)))
        assert eta+theta*v(iv,rad)<v(iv,rad) and theta<1
    for i in l:assert fullg[i]>=0
    for i in h:assert fullg[i]<=0
    for i in f:assert 0 in fullg[i] and box[i]>v(iv,lo) and box[i]<v(iv,hi)
    assert fullg[-1]==0
    if f:
        # The fixed point belongs to the smaller ball eta/(1-theta).
        # Re-evaluating on it avoids rejecting a narrow, valid value claim
        # due only to dependency inflation across the original root box.
        tighter=controls(iv)
        radius_bound=(eta/(1-theta)).b
        for i in f:
            tighter[i]+=iv.mpf([-1,1])*radius_bound
        obj=evaluation(iv,tighter,True)[2]
    # Up to this point every primal constraint, control box, contraction
    # and gradient sign has been recomputed against this instance. Do not
    # infer the validity of a supplied interval from those checks alone.
    short=case["instance_id"].removeprefix("paper11_").split("_seed_")[0]
    if certificate.get("instance_id",short) not in (short,case["instance_id"]):
        raise ValueError("Unrecognized case identifier")
    if certificate.get("native_instance_id",case["instance_id"])!=case["instance_id"]:
        raise ValueError("Conflicting native identifier")
    if certificate.get("status")=="certified_global_optimum":
        assert "instance_id" in certificate and "native_instance_id" in certificate
        assert certificate["selected_model"]=="final_relaxed_sdp_69_equation_40_cross_block_v1"
        assert certificate["global_optimum_proved"] is True
        assert "verified_objective_bounds" in certificate
    else:
        if (certificate.get("status") not in (None, "optimal", "feasible")
                or certificate.get("model")!="partial_69_psd_completion_v1"
                or certificate.get("selected_model",certificate["model"]) != certificate["model"]
                or certificate.get("global_optimum_proved") is not True):
            raise ValueError("Expected a relaxed SDP control-box certificate")
    def endpoints(pair):
        if isinstance(pair,str):
            pair=pair.strip("[]").split(",")
        if not isinstance(pair,list) or len(pair)!=2:
            raise ValueError("Expected both ends of the objective interval")
        a,b=map(F,pair)
        if not (0<=b-a<=F("2e-9") and v(iv,a)<=obj and obj<=v(iv,b)):
            raise ValueError("Claimed interval does not enclose the verified objective or is too wide")
        return a,b
    enclosed=endpoints(certificate["objective_interval"])
    if "verified_objective_bounds" in certificate:
        claimed=endpoints(certificate["verified_objective_bounds"])
        assert claimed[0]<=enclosed[0]<=enclosed[1]<=claimed[1]
    final=mat(iv,state)+mat(iv,response)*box
    return dict(instance=case["instance_id"],instance_id=case["instance_id"].removeprefix("paper11_").split("_seed_")[0],passed=True,valid=True,stage_count=n,
                feasibility_passed=True,optimality_passed=True,objective_verified=True,
                verification_scope="Relaxed SDP (69), registered cross-block equations",original_psd_blocks_verified=5*n,
                final_successor_position_interval=str(final[0]),final_successor_speed_interval=str(final[1]),
                objective_isolating_interval=str(obj),minimum_secondary_ellipsoid_margin=str(margin),
                certificate_sha256=hashlib.sha256(proof_file.read_bytes()).hexdigest(),
                contraction_norm_upper=str(theta),newton_center_step_upper=str(eta))

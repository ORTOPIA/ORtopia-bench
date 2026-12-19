"""Independent convex optimum, GP posterior and original physical-constraint verification."""
import argparse
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path
from statistics import NormalDist

import numpy as np

if not __debug__:
    raise RuntimeError('Independent verification requires assertions enabled')


def q(x):return F(str(x))
def vector(x):return [q(z) for z in x]
def root_upper(x):
    precision=2**64
    k=math.isqrt((x.numerator*precision**2)//x.denominator)
    return F(k+int(k*k*x.denominator<x.numerator*precision**2),precision)


def control_array(raw, count, dtype):
    import base64,zlib,numpy as np
    stream=zlib.decompressobj()
    size=count*np.dtype(dtype).itemsize
    decoded=stream.decompress(base64.b64decode(raw,validate=True),size+1)
    if len(decoded)!=size or not stream.eof or stream.unused_data:raise ValueError("Incomplete physical trajectory")
    return np.frombuffer(decoded,dtype=dtype)


def platoon_quantities(case):
    import numpy as np
    from fractions import Fraction
    n,m=case["N"],case["N_a"]
    h=case["T"];t0=case["k"];initial=case["initial"]["current"]
    if n<1 or m<2 or case["hv_count"]!=1 or h!=.25 or initial["sample_index"]!=t0:raise ValueError("Invalid single platoon")
    if case["active_v_ref"]!=case["v_ref"][:n] or len(case["active_v_ref"])!=n or case["indices"]["velocity_cost_state_times"]!=list(range(t0+1,t0+n+1)):raise ValueError("Invalid tracking horizon")
    unit=2**24
    def dyadic(values,factor):
        exact=[Fraction(str(value))*factor for value in values]
        if any(v.denominator!=1 for v in exact):raise ValueError("Starting data not on the registered dyadic grid")
        return np.array(list(map(int,exact)),dtype=np.int64)
    x0=dyadic(initial["av_velocities"],unit);p0=dyadic(initial["av_positions"],unit*4)
    target=dyadic(case["active_v_ref"],unit)
    weights=[case["weights"][key] for key in ("R","Q_1","Q_2")]
    if len(x0)!=m or len(p0)!=m or any(type(w) is not int or w<=0 for w in weights):raise ValueError("Invalid fleet or objective")
    return n,m,unit,x0,p0,target,weights


def audit_platoon(case,delta,position,submitted_gp=None):
    import math
    import numpy as np
    from fractions import Fraction as Q
    from statistics import NormalDist
    from gp_numeric import digest,nominal,prepare_gp,rat,root_upper,vec
    n,m,unit,initial,start,target,weights=platoon_quantities(case)
    R,A,B=weights
    speed=np.vstack((initial,initial+np.cumsum(delta,axis=0,dtype=np.int64)))
    if not np.array_equal(position[0],start) or np.any(position[1:]-position[:-1]!=speed[:-1]):
        raise ValueError("Position transition failed")
    lim=case["bounds"]
    if delta.min()*4<lim["acc_min"]*unit or delta.max()*4>lim["acc_max"]*unit or speed.min()<lim["v_min"]*unit or speed.max()>lim["v_max"]*unit:raise ValueError("Speed or acceleration limit failed")
    spacing=case["safety"]["Delta"]
    if np.min(position[:,:-1]-position[:,1:])<spacing*4*unit:raise ValueError("Inter-vehicle gap failed")
    ix=speed[1:];next_diff=np.vstack((delta[1:],np.zeros(m,dtype=np.int64)))
    grad=R*16*(delta-next_diff);grad[:,0]+=A*(ix[:,0]-target)
    adjacent=ix[:,:-1]-ix[:,1:];grad[:,:-1]+=B*adjacent;grad[:,1:]-=B*adjacent
    def norm2(z):
        bound=int(np.max(np.abs(z)))
        if bound==0:return 0
        flat=z.reshape(-1)
        if bound>=2**31:return sum(int(x)**2 for x in flat)
        chunk=max(1,min(65536,(2**62)//(bound**2)))
        return sum(int(np.dot(part,part)) for pos in range(0,len(flat),chunk) for part in [flat[pos:pos+chunk]])
    objective=Q(R*16*norm2(delta)+A*norm2(ix[:,0]-target)+B*norm2(adjacent),unit**2)
    # For a perturbation with fixed initial speeds, ||v||^2 <= N^2 ||Dv||^2.
    error=Q(norm2(grad)*n*n,16*R*unit**2)
    arx=case["arx"];aa,bb=vec(arx["c"]),vec(arx["b"])
    if arx["artifact"]["c"]!=arx["c"] or arx["artifact"]["b"]!=arx["b"] or digest(arx["artifact"])!=arx["provenance"]["artifact_sha256"]:raise ValueError("ARX artifact differs")
    posterior,alpha,mean_bound,_=prepare_gp(case,aa,bb)
    prob=rat(case["safety"]["p_def"]);zu=root_upper(1/(1-prob)) if prob>Q(1,2) else Q(0)
    now=case["initial"]["current"];k=case["k"];h=Q(1,4)
    nompos=rat(now["hv_position"]);mu=float(nompos);var=0.;trace=[]
    hist=case["initial"]["velocity_history"]
    hv={r["sample_index"]-k:rat(r["hv_velocity"]) for r in hist}
    av={r["sample_index"]-k:rat(r["last_av_velocity"]) for r in hist}
    if set(hv)!=set(av) or set(hv)!=set(range(-4,0)):raise ValueError("Missing ARX history")
    for t in range(n+1):
        tail_pos=Q(int(position[t,-1]),4*unit)
        if tail_pos-nompos-t*h*mean_bound-spacing-zu*root_upper(t*h*h*alpha)<0:raise ValueError("Robust human-vehicle gap failed")
        if float(tail_pos)-spacing-mu-NormalDist().inv_cdf(float(prob))*math.sqrt(var)<0:raise ValueError("Posterior gap failed")
        trace.append([mu,var])
        if t==n:break
        av[t]=Q(int(speed[t,-1]),unit)
        hv[t]=nominal(aa,bb,[hv[t-i] for i in range(1,5)],[av[t-i] for i in range(1,5)])
        if t==0 and hv[t]!=rat(now["hv_velocity"]):raise ValueError("Human initial velocity failed")
        mean,variance,_=posterior([float(hv[t-1]),float(av[t-1])])
        nompos+=h*hv[t];mu+=float(h)*(float(hv[t])+mean);var+=float(h*h)*variance
    if submitted_gp is not None:
        actual=np.array(submitted_gp,dtype=float);expected=np.array(trace)
        if actual.shape!=expected.shape or not np.allclose(actual,expected,rtol=1e-12,atol=1e-10):raise ValueError("GP posterior differs")
    return objective,error,trace


def exact_platoon_descriptor(case, delta, position):
    """Certify feasibility of the exact rational stationary speed trajectory."""
    import numpy as np

    n,m,unit,initial,start,target,weights=platoon_quantities(case)
    R,A,B=weights
    w=16*R
    speed=np.vstack((initial,initial+np.cumsum(delta,axis=0,dtype=np.int64)))
    ix=speed[1:]
    differences=np.vstack((delta[1:],np.zeros(m,dtype=np.int64)))
    residual=w*(delta-differences)
    residual[:,0]+=A*(ix[:,0]-target)
    adjacent=ix[:,:-1]-ix[:,1:]
    residual[:,:-1]+=B*adjacent
    residual[:,1:]-=B*adjacent
    # The stationary system is M = w times the anchored temporal Laplacian
    # plus the spatial Laplacian and nonnegative lead tracking diagonal.
    # M^-1 is entrywise nonnegative by the discrete maximum principle on
    # the connected anchored graph. A row-constant temporal barrier solves
    # w L_time b = max_j |residual[t,j]|. The spatial term vanishes on b,
    # and adding the lead tracking diagonal only increases M b.
    maxima=list(map(int,np.max(np.abs(residual),axis=1)))
    cumulative=[]
    suffix=sum(maxima)
    current=0
    for value in maxima:
        current+=suffix
        cumulative.append(current)
        suffix-=value
    radius=[F(0)]+[F(value,w*unit) for value in cumulative]
    position_error=[F(0)]
    for value in radius[:-1]:
        position_error.append(position_error[-1]+value/4)

    limits={k:q(v) for k,v in case['bounds'].items()}
    spacing=q(case['safety']['Delta'])
    speed_min=np.min(speed,axis=1)
    speed_max=np.max(speed,axis=1)
    acc_min=np.min(delta,axis=1)
    acc_max=np.max(delta,axis=1)
    gap_min=np.min(position[:,:-1]-position[:,1:],axis=1)
    speed_slack=min(min(F(int(low),unit)-limits['v_min'],limits['v_max']-F(int(high),unit))-r
                    for low,high,r in zip(speed_min,speed_max,radius))
    accel_slack=min(min(F(4*int(low),unit)-limits['acc_min'],limits['acc_max']-F(4*int(high),unit))
                    -4*(radius[t]+radius[t+1]) for t,(low,high) in enumerate(zip(acc_min,acc_max)))
    follower_slack=min(F(int(gap),4*unit)-spacing-2*error for gap,error in zip(gap_min,position_error))
    if min(speed_slack,accel_slack,follower_slack)<0:
        raise ValueError('Exact stationary point is not enclosed in all AV physical bounds')

    from gp_numeric import prepare_gp, nominal, vec
    c,b=vec(case['arx']['c']),vec(case['arx']['b'])
    _,alpha,mean_bound,_=prepare_gp(case,c,b)
    probability=q(case['safety']['p_def'])
    if not 0<probability<1:
        raise ValueError('Invalid original probability')
    z=root_upper(F(1)/(1-probability)) if probability>F(1,2) else F(0)
    # Use the signed impulse recurrence before taking absolute values;
    # a coefficient-wise absolute ARX recursion discards the stable cancellations.
    response=[F(0)]
    for t in range(1,n+1):
        value=b[t-1] if t<=len(b) else F(0)
        value-=sum(c[i-1]*response[t-i] for i in range(1,min(len(c),t)+1))
        response.append(value)
    impulse_norm=sum(abs(v) for v in response)
    largest_human_velocity_error=impulse_norm*radius[-1]
    current=case['initial']['current']
    stage=case['k']
    hv={r['sample_index']-stage:q(r['hv_velocity']) for r in case['initial']['velocity_history']}
    last={r['sample_index']-stage:q(r['last_av_velocity']) for r in case['initial']['velocity_history']}
    human_position=q(current['hv_position'])
    human_slack=None
    for t in range(n+1):
        uncertainty=F(t,4)*mean_bound+z*root_upper(F(t,16)*alpha)
        candidate_slack=F(int(position[t,-1]),4*unit)-human_position-spacing-uncertainty
        # The Cauchy-Schwarz GP mean and covariance bounds apply to all
        # exact queries, not just the approximate companion's queries.
        candidate_slack-=position_error[t]+F(t,4)*largest_human_velocity_error
        human_slack=candidate_slack if human_slack is None else min(human_slack,candidate_slack)
        if t<n:
            last[t]=F(int(speed[t,-1]),unit)
            hv[t]=nominal(c,b,[hv[t-i] for i in range(1,5)],[last[t-i] for i in range(1,5)])
            human_position+=hv[t]/4
    if human_slack<0:
        raise ValueError('Exact stationary point does not have a certified robust human safety margin')

    return dict(encoding='exact_rational_platoon_stationarity_v1',
                speed=dict(system='M v = b for all N future speeds and all autonomous vehicles',
                           M='16 R times the anchored temporal path Laplacian plus Q_2 times the spatial path Laplacian plus Q_1 on the lead-vehicle diagonal',
                           rhs='Q_1 times the source lead reference speed in each row plus 16 R times fixed initial speed in the first time row',
                           shape=[n,m],initial='exact input measurement'),
                position_and_control='Exact forward quarter-second position update and four times the successive speed increment.',
                human_trajectory='Exact input ARX recursion and source squared-exponential GP posterior on the exact reconstructed queries.',
                exact_objective=dict(formula='16 R ||v_initial||^2 + Q_1 ||v_ref||^2 - b^T M^(-1) b',
                                     point='unique rational speed vector defined above'),
                enclosure=dict(maximum_speed_error=str(radius[-1]),maximum_position_error=str(position_error[-1]),
                               minimum_speed_slack=str(speed_slack),minimum_acceleration_slack=str(accel_slack),
                               minimum_av_spacing_slack=str(follower_slack),minimum_robust_human_spacing_slack=str(human_slack),
                               finite_arx_impulse_absolute_sum=str(impulse_norm)),
                optimality='Strict convexity from temporal effort anchored at fixed speeds, exact stationary equations and full original feasibility from rational interval enclosures.')


def verify_platoon_sparse(case,solution):
    from fractions import Fraction
    n,m,unit,*_=platoon_quantities(case)
    if solution.get("instance_id")!=case["instance_id"] or solution.get("status") not in ("feasible_with_certified_objective_interval","OPTIMAL_IMPLICIT_EXACT") or solution.get("speed_scale")!=unit or solution.get("position_scale")!=4*unit:raise ValueError("Wrong instance, claim or scale")
    delta=control_array(solution["speed_increment_le32"],n*m,"<i4").reshape(n,m).astype("int64")
    position=control_array(solution["positions_le64"],(n+1)*m,"<i8").reshape(n+1,m)
    # Bound every submitted position before taking integer differences.
    if position.min() < -2**60 or position.max()>2**60:raise ValueError("Invalid position magnitude")
    objective,gap,trace=audit_platoon(case,delta,position,solution["human_mean_and_variance"])
    if Fraction(solution["objective"])!=objective or Fraction(solution["objective_lower_bound"])!=objective-gap or Fraction(solution["absolute_gap_bound"])!=gap:raise ValueError("Incorrect exact objective or residual bound")
    if solution.get("size")!={"variables_lower_bound":n*m,"constraints_lower_bound":2*n*m}:raise ValueError("Incorrect dimension")
    report=dict(passed=True,state_transitions_checked=2*n*m,objective=str(objective),absolute_gap_bound=str(gap))
    submitted=solution
    expected_exact=lambda:exact_platoon_descriptor(case,delta,position)
    if submitted.get('status')=='OPTIMAL_IMPLICIT_EXACT':
        if submitted.get('exact_solution')!=expected_exact():
            raise ValueError('Incorrect implicit optimum or exact source enclosure')
        report.update(global_optimum_verified=True,
                      exact_solution_encoding=submitted['exact_solution']['encoding'],
                      numeric_objective_semantics='the numeric objective and positive interval belong to the feasible dyadic companion')
    return report


def verify(raw,s):
    inp=json.loads(raw)
    assert s["instance_id"]==inp["instance_id"] and s["input_sha256"]==hashlib.sha256(raw).hexdigest()
    if inp.get("control_encoding")=="dyadic_platoon_v1":return verify_platoon_sparse(inp,s)
    assert s["status"]=="OPTIMAL" and s["global_optimum_proved"] is True
    n,m,k,h=inp["N"],inp["N_a"],inp["k"],q(inp["T"])
    A,B,R=[q(inp["weights"][x]) for x in ("Q_1","Q_2","R")]
    assert min(A,B,R,h)>0 and (n,m)==(s["horizon"],s["fleet"])
    target=vector(inp["v_ref"][:n])
    if "active_v_ref" in inp:assert vector(inp["active_v_ref"])==target
    assert len(s["stages"])==n+1 and len(s["posterior"])==n
    allv=[vector(row["av_speed"]) for row in s["stages"]]
    allp=[vector(row["av_position"]) for row in s["stages"]]
    allu=[vector(row["acceleration"]) for row in s["stages"][:-1]]
    cur=inp["initial"]["current"]
    assert allv[0]==vector(cur["av_velocities"]) and allp[0]==vector(cur["av_positions"])
    lo,hi,al,ah=[q(inp["bounds"][label]) for label in ("v_min","v_max","acc_min","acc_max")]
    safety=q(inp["safety"]["Delta"])
    prob=q(inp["safety"]["p_def"])
    assert 0<prob<1
    z=NormalDist().inv_cdf(float(prob))
    # A random variable with unit variance has this upper quantile bound (Chebyshev).
    zu=root_upper(1/(1-prob)) if prob>F(1,2) else F(0)
    G=inp["gp"]
    alpha,tau=q(G["sigma_f_squared"]),q(G["sigma_squared"])
    assert alpha>0 and tau>0
    ys=vector(G["g"][0])
    # Cauchy–Schwarz in (K+tau I)^-1 and the positive posterior Schur complement.
    mean_bound=root_upper(alpha*sum(x*x for x in ys)/tau)
    X=np.asarray(G["a"],dtype=float).T; y=np.asarray(G["g"][0],dtype=float)
    length=np.asarray(G["L"],dtype=float)
    np.linalg.cholesky(length)
    inverse=np.linalg.inv(length)
    kernel=lambda dx:float(alpha)*np.exp(-np.einsum("...i,ij,...j->...",dx,inverse,dx)/2)
    gram=kernel(X[:,None,:]-X[None,:,:])+float(tau)*np.eye(len(X))
    beta=np.linalg.solve(gram,y)
    nominal_position=q(cur["hv_position"]); human_mean=float(nominal_position);human_variance=0.0
    hist=inp["initial"]["velocity_history"]
    hv={row["sample_index"]-k:q(row["hv_velocity"]) for row in hist}
    last={row["sample_index"]-k:q(row["last_av_velocity"]) for row in hist}
    assert set(hv)==set(last)==set(range(-4,0))
    last.update({i:row[-1] for i,row in enumerate(allv)})
    arx=vector(inp["arx"]["c"]);lead=vector(inp["arx"]["b"])
    assert len(arx)==len(lead)==4
    objective=F(0);smallest=None
    for t,row in enumerate(s["stages"]):
        assert row["time"]==k+t and len(allp[t])==len(allv[t])==m
        assert all(lo<=v<=hi for v in allv[t])
        assert all(a-b>=safety for a,b in zip(allp[t],allp[t][1:]))
        slack=allp[t][-1]-nominal_position-t*h*mean_bound-safety-zu*root_upper(t*h*h*alpha)
        reported=q(row["lower_bound_chance_slack"])
        assert 0<=reported<=slack
        smallest=slack if smallest is None else min(smallest,slack)
        near=lambda x,y:math.isclose(x,y,abs_tol=1e-10,rel_tol=1e-11)
        assert near(human_mean,row["human_position_mean"]) and near(human_variance,row["human_position_variance"])
        assert near(float(allp[t][-1]-safety)-human_mean-z*math.sqrt(human_variance),row["numeric_chance_slack"])
        if t:
            objective+=A*(allv[t][0]-target[t-1])**2+B*sum((a-b)**2 for a,b in zip(allv[t],allv[t][1:]))
            for j,x in enumerate(allv[t]):
                derivative=R*(x-allv[t-1][j])/(h*h)
                if t<n:derivative+=R*(x-allv[t+1][j])/(h*h)
                if j==0:derivative+=A*(x-target[t-1])
                if j>0:derivative+=B*(x-allv[t][j-1])
                if j+1<m:derivative+=B*(x-allv[t][j+1])
                assert derivative==0
        if t==n:continue
        assert len(allu[t])==m and all(al<=a<=ah for a in allu[t])
        assert all(p+h*v==nextp for p,v,nextp in zip(allp[t],allv[t],allp[t+1]))
        assert all(v+h*a==nextv for v,a,nextv in zip(allv[t],allu[t],allv[t+1]))
        objective+=R*sum(a*a for a in allu[t])
        hv[t]=sum(lead[i-1]*last[t-i]-arx[i-1]*hv[t-i] for i in range(1,5))
        if t==0:assert hv[t]==q(cur["hv_velocity"])
        query=s["posterior"][t]
        pair=[hv[t-1],last[t-1]]
        assert query["time"]==k+t and query["input_time"]==k+t-1
        assert vector(query["input_pair"])==pair and q(query["nominal_human_speed"])==hv[t]
        cross=kernel(X-np.asarray(pair,dtype=float))
        dm=float(cross@beta);dv=float(alpha)-float(cross@np.linalg.solve(gram,cross))
        assert 0<=dv<=float(alpha)*(1+1e-11)
        assert near(dm,query["posterior_mean"]) and near(dv,query["posterior_variance"])
        nominal_position+=h*hv[t];human_mean+=float(h)*(float(hv[t])+dm);human_variance+=float(h*h)*dv
    assert objective==q(s["exact_lower_bound"])==q(s["objective_value"])
    return dict(passed=True,instance_id=s["instance_id"],global_optimum_verified=True,
                objective=str(objective),stationarity_equalities=n*m,GP_rows=n,minimum_guaranteed_spacing_slack=str(smallest),
                proof="Strict convexity follows from the positive effort weight on successive speed differences anchored at fixed initial speeds. "
                      "Exact stationarity gives a global lower bound on all speed vectors. Original physical, Gaussian-process, chance and bound constraints are satisfied by the returned witness.")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    for flag in ("instance","solution","output"):p.add_argument("--"+flag,type=Path,required=True)
    o=p.parse_args()
    result=verify(o.instance.read_bytes(),json.loads(o.solution.read_bytes()))
    result["solution_sha256"]=hashlib.sha256(o.solution.read_bytes()).hexdigest()
    o.output.parent.mkdir(exist_ok=True,parents=True)
    o.output.write_text(json.dumps(result,indent=2),encoding="utf8")

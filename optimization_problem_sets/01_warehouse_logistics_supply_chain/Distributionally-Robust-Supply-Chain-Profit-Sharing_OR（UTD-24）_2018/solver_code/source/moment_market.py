"""Explicit moment-ambiguity probabilities at the recovered capacity of the original single contract."""
import base64
import math
import os
from pathlib import Path
import time
import zlib
import numpy as np


def moment_input(data,count):
    if int(count)<8:raise ValueError("At least eight distinct ambiguity atoms required")
    d=dict(data)
    d["ambiguity_support"]={"format":"rank-two-contact-probabilities-v1","atoms":int(count),
        "scope":"At the recovered capacity Q, two analytic contact atoms and an interval of other feasible price-demand atoms all compete in the same moment optimization (3)/(4). Exactness is checked for the submitted reference Q.",
        "axis_order":"Interior grid in ascending demand (selected by moment_atoms), then lower endpoint, upper endpoint, mean demand, negative contact, positive contact. All prices follow the rank-two affine moment support.",
        "primal_format":"All probabilities as base64(zlib(little-endian float64 in axis order)). The inner objective is gross worst-case revenue, separate from retailer profit (21)."}
    d["ambiguity_support"].update(solver_coordinates="ordered_demand_cdf_v1",
        cdf_submission="cdf_demand_f64z contains Pr(D<=d_j) in increasing demand order for every cut except the terminal one. Alternatively supply probabilities_f64z in the published atom order.")
    d["metadata"]=dict(d["metadata"],size_axis="original moment ambiguity law at the recovered contract",
        structural_size_claim="One original outer contract, one 3-by-3 moment matrix, and a finite explicit inner ambiguity law certified at the recovered capacity.")
    return d


def moment_atoms(d,Q):
    m=np.array(d["moments_matrix"],dtype=float)
    if m.shape!=(3,3) or not np.isfinite(m).all() or not np.allclose(m,m.T,atol=1e-12) or m[2,2]!=1:
        raise ValueError("Invalid physical moment matrix")
    p2,pd,p=m[0];_,d2,mu=m[1]
    vp=p2-p*p;vd=d2-mu*mu;cov=pd-p*mu
    if vd<=0 or vp<=0 or abs(vp*vd-cov*cov)>1e-10*max(1.,vp*vd):
        raise ValueError("The explicit support requires nondegenerate rank-two moments")
    sigma=math.sqrt(vd);b=cov/vd;a=p-b*mu
    if Q<=0 or not math.isfinite(Q):raise ValueError("The submitted contract has no positive finite capacity")
    V=vd+(mu-Q)**2;c=math.sqrt(p2/V)
    am=(p/c-(mu-Q))/2;ap=(p/c+(mu-Q))/2
    bm=(V-(pd-Q*p)/c)/2;bp=(V+(pd-Q*p)/c)/2
    if min(am,ap,bm,bp)<=0:raise ValueError("No two nonnegative interior contact masses for this contract")
    neg=Q-bm/am;pos=Q+bp/ap;wneg=am*am/bm;wpos=ap*ap/bp
    if not (0<=neg<mu<pos and min(a+b*neg,a+b*pos)>=0 and abs(wneg+wpos-1)<1e-8):
        raise ValueError("Moment contact law is infeasible at this capacity")
    minD=max(0.,-a/b) if b>0 else 0.
    maxD=(-a/b) if b<0 else math.inf
    lo=(minD+neg)/2;hi=pos+min((pos-mu)/2,(maxD-pos)/2)
    if not (lo<neg<pos<hi):raise ValueError("The contacts do not admit an extended nonnegative-price support")
    count=int(d["ambiguity_support"]["atoms"])
    if count<8 or count>50_000_000:raise ValueError("Invalid explicit atom count")
    special=np.array([lo,hi,mu,neg,pos])
    candidate=np.linspace(lo,hi,count+2,dtype=float)[1:-1]
    keep=np.ones(len(candidate),dtype=bool)
    for value in (mu,neg,pos):keep &= abs(candidate-value)>1e-13*max(1.,abs(value))
    grid=candidate[keep][:count-5];ds=np.r_[grid,special]
    if len(ds)!=count or np.any(np.diff(grid)<=0):raise ValueError("Incomplete distinct support")
    prices=a+b*ds
    if np.min(prices)<-1e-10:raise ValueError("Negative price on the ambiguity support")
    return dict(demand=ds,price=prices,y=(ds-mu)/sigma,mu=mu,sigma=sigma,affine=[a,b],weights=(wneg,wpos),
                contacts=(neg,pos),cs_gross_lower=float((pd+Q*p-math.sqrt(p2*V))/2))


def moment_pack(w):
    return base64.b64encode(zlib.compress(np.asarray(w,dtype="<f8").tobytes(),6)).decode("ascii")


def moment_unpack(d,law):
    n=int(d["ambiguity_support"]["atoms"]);size=8*n
    value=law.get("probabilities_f64z")
    if not isinstance(value,str) or len(value)>2*size+1024:raise ValueError("Invalid full ambiguity probability vector")
    z=zlib.decompressobj()
    try:
        b=z.decompress(base64.b64decode(value,validate=True),size+1)
    except (ValueError,zlib.error) as exc:raise ValueError("Invalid full ambiguity probability vector") from exc
    if len(b)!=size or not z.eof or z.unused_data or z.unconsumed_tail:raise ValueError("Incorrect ambiguity atom axis length")
    w=np.frombuffer(b,dtype="<f8")
    if not np.isfinite(w).all():raise ValueError("Nonfinite probability")
    return w


def moment_distribution_report(d,Q,law,axes=None):
    axes=axes or moment_atoms(d,Q)
    if "cdf_demand_f64z" in law:
        if "probabilities_f64z" in law:raise ValueError("Supply one probability representation")
        count=len(axes["demand"])
        cdf=moment_unpack({"ambiguity_support":{"atoms":count-1}},{"probabilities_f64z":law["cdf_demand_f64z"]})
        order=np.argsort(axes["demand"]);w=np.empty(count)
        w[order]=np.diff(cdf,prepend=0.,append=1.)
    else:
        w=moment_unpack(d,law)
    ds,ps=axes["demand"],axes["price"];cost=ps*np.minimum(Q,ds)
    S=np.array(d["moments_matrix"]);target=np.array([1,S[0,2],S[1,2],S[0,0],S[0,1],S[1,1]],dtype=float)
    measured=np.array([np.sum(w),np.dot(w,ps),np.dot(w,ds),np.dot(w,ps*ps),np.dot(w,ps*ds),np.dot(w,ds*ds)])
    deviation=float(np.max(abs(measured-target)/np.maximum(1.,abs(target))))
    gross=float(w@cost);reported=law.get("gross_revenue")
    if not isinstance(reported,(int,float)) or not math.isfinite(reported):raise ValueError("Missing finite inner gross revenue")
    violations=[]
    if float(w.min()) < -1e-11:violations.append("negative ambiguity probability")
    if deviation>2e-9:violations.append("input mass, price, demand, cross or second moments")
    if abs(reported-gross)>2e-9*max(1,abs(gross)):violations.append("inner gross revenue")
    contact_gap=gross-axes["cs_gross_lower"]
    if contact_gap< -2e-8*max(1.,gross):violations.append("violated unrestricted Cauchy lower bound")
    return dict(passed=not violations,violations=violations,variables=len(w),constraints=3,
                full_moment_coordinates_checked=6,probability_bounds_checked=len(w),maximum_relative_moment_error=deviation,
                total_mass=float(measured[0]),minimum_probability=float(w.min()),positive_probabilities=int(np.count_nonzero(w>0)),
                independent_inner_gross_revenue=gross,unrestricted_inner_gross_lower=axes["cs_gross_lower"],inner_gross_gap=contact_gap,
                inner_optimal_at_submitted_Q=bool(abs(contact_gap)<=2e-8*max(1.,abs(gross))),
                method="explicit ambiguity mass, nonnegativity, five moments, affine price support and Cauchy bound at the recovered Q")


def moment_positive(d,Q,axes):
    # Three independent mass/standardized-moment rows. Widening the two
    # original contacts makes the mean/variance vector strictly interior to
    # the triangle of the widened endpoints and mean. Consequently a small
    # positive common mass can be placed on every enumerated atom.
    y=axes["y"];n=len(y);M=np.vstack((np.ones(3),y[-5:-2],y[-5:-2]**2))
    target=np.array([1.,0.,1.]);pop=np.array([1.,float(y.mean()),float(np.mean(y*y))])
    uniform=.01
    while uniform>1e-11:
        triple=np.linalg.solve(M,target-uniform*pop)
        if min(triple)>1e-10:break
        uniform*=.5
    else:raise ValueError("Could not construct a strictly positive admissible ambiguity law")
    w=np.full(n,uniform/n);w[-5:-2]+=triple
    value=float(w@(axes["price"]*np.minimum(Q,axes["demand"])))
    out=dict(probabilities_f64z=moment_pack(w),gross_revenue=value)
    checked=moment_distribution_report(d,Q,out,axes)
    if not checked["passed"] or checked["positive_probabilities"]!=n:raise ValueError(checked)
    # Test one construction per atom simultaneously in chunks. A chosen atom
    # takes epsilon mass and three shared endpoint/mean masses repair the
    # original moments. This witnesses a visible individual change even when
    # the all-positive distribution has many tiny positive coordinates.
    inverse=np.linalg.inv(M);epsilon=.01
    while epsilon>1e-9:
        least=1.
        for j in range(0,n,65536):
            block=y[j:j+65536]
            rhs=np.vstack((np.full(len(block),1-epsilon),-epsilon*block,1-epsilon*block*block))
            least=min(least,float(np.min(inverse@rhs)))
        if least>=0:break
        epsilon*=.5
    else:raise ValueError("Individual feasible-mass check failed")
    checked["every_atom_individually_feasible_mass"]=epsilon
    return out,checked


def moment_solve_inner(d,outer,limit):
    import gurobipy as gp
    Q=float(outer["variables"]["recovered"]["Q"]);a=moment_atoms(d,Q);n=len(a["demand"]);y=a["y"];cost=a["price"]*np.minimum(Q,a["demand"])
    analytic=np.zeros(n);analytic[-2:]=a["weights"]
    cdf=(d["ambiguity_support"].get("solver_coordinates")=="ordered_demand_cdf_v1")
    if cdf:
        w,native=solve_demand_cdf(a,Q,limit)
    else:
        matrix=np.column_stack((np.ones(n),y,y*y)).ravel()
        r=np.tile(np.arange(3,dtype=np.int32),n);ptr=np.arange(0,3*n+1,3,dtype=np.int32)
        with gp.Env(empty=True) as env:
            env.setParam("OutputFlag",0);env.setParam("Threads",1);env.setParam("TimeLimit",max(.01,limit-1))
            if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
            env.start()
            with gp.loadModel(env=env,numvars=n,numconstrs=3,obj=cost,constr_csc=(matrix,r,ptr),sense=["="]*3,rhs=[1.,0.,1.]) as model:
                del matrix,r,ptr
                model.Params.Method=1;model.Params.Presolve=0;model.Params.FeasibilityTol=1e-9;model.Params.OptimalityTol=1e-9
                # Two strictly positive contacts plus mean form a nonsingular
                # feasible three-column simplex basis, with zero mass at the mean.
                basis=np.full(n,-1,dtype=np.int32);basis[-3:]=0
                model.setAttr("VBasis",basis);model.setAttr("CBasis",[-1]*3);model.optimize()
                if model.Status!=2:raise ValueError("The actual finite ambiguity LP did not reach optimality")
                native=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                            raw_status=model.Status,runtime_seconds=model.Runtime,objective=model.ObjVal,
                            native_dual_rows=model.getAttr("Pi"),peak_allocated_GB=model.MaxMemUsed)
                w=np.array(model.getAttr("X"))
    # Preserve the exact two-contact extremal distribution. The native LP bound
    # and original unrestricted ambiguity bound independently bracket its value.
    gross=float(analytic@cost);law=dict(probabilities_f64z=moment_pack(analytic),gross_revenue=gross)
    native_law=dict(probabilities_f64z=moment_pack(w),gross_revenue=float(w@cost))
    checked=moment_distribution_report(d,Q,law,a);native_checked=moment_distribution_report(d,Q,native_law,a)
    if not (checked["passed"] and checked["inner_optimal_at_submitted_Q"] and native_checked["passed"] and
            abs(native["objective"]-gross)<=2e-8*max(1.,gross)):raise ValueError((checked,native_checked,native))
    _,alternative=moment_positive(d,Q,a)
    original=dict(outer);original["variables"]=dict(outer["variables"],worst_case_law=law)
    original["outer_solver_metadata"]=outer["solver_metadata"];original["solver_metadata"]=native
    original["worst_case_check"]=checked;original["native_law_check"]=native_checked
    original["positive_feasible_distribution"]=dict(positive_atom_masses=alternative["positive_probabilities"],
          smallest_mass=alternative["minimum_probability"],max_relative_moment_error=alternative["maximum_relative_moment_error"],
          gross_revenue=alternative["independent_inner_gross_revenue"],every_atom_individually_feasible_mass=alternative["every_atom_individually_feasible_mass"])
    original["model_layers"]={"outer_original_independent_contracts":1,"outer_native_variables":18,"outer_objective":"retailer profit (21)",
       "inner_original_probability_variables":n,"inner_independent_moment_equalities":3,"inner_objective":"gross robust sales revenue in (3)/(4)",
       "scope":"The finite inner LP equals the unrestricted original ambiguity value at this recovered Q: an admissible distribution attains its unrestricted Cauchy lower bound. The original outer model is solved unchanged."}
    if cdf:
        original["model_layers"].update(inner_cdf_variables=n-1,inner_order_constraints=n-2,inner_moment_rows=2,
            terminal_cdf=1,physical_probability_coordinates=n,
            native_scope="One ordered demand distribution, with equivalent original moments. Terminal F=1 is built in. Atom masses are recovered by successive differences.")
    return original

def moment_cli_if_selected(entry):
    """Called by the original solver before its ordinary CLI entry."""
    import argparse,hashlib,json,subprocess,sys,tempfile
    ap=argparse.ArgumentParser(add_help=False)
    ap.add_argument("--instance");ap.add_argument("--output");ap.add_argument("--time-limit",type=float,default=3600)
    ap.add_argument("--validate-only",action="store_true")
    opt,_=ap.parse_known_args()
    if not opt.instance or not Path(opt.instance).is_file() or opt.validate_only:return None
    data=json.loads(Path(opt.instance).read_bytes())
    if data.get("ambiguity_support",{}).get("format")!="rank-two-contact-probabilities-v1":return None
    import __main__ as native
    from exact_sharing import solve_sharing_exact
    solve_sharing_exact(opt.instance,opt.output,opt.time_limit,native)
    return 0


def moment_reference_check(d,outer_report,candidate):
    try:
        if not outer_report.get("passed"):return dict(passed=False,state="rejected",check_completed=True,details=outer_report)
        v=candidate["variables"];q=float(v["model_variables"]["q"])
        if "worst_case_law" not in v or not isinstance(v["worst_case_law"],dict):
            raise ValueError("Missing explicit inner ambiguity distribution")
        inner=moment_distribution_report(d,q,v["worst_case_law"])
        details=dict(inner,variables=inner["variables"]+1,constraints=inner["constraints"]+2,
              original_outer_scalars=1,original_outer_interval_inequalities=2,independent_inner_moment_equalities=3,
              inner_probability_variables=inner["variables"],physical_moment_matrix=[3,3],retailer_profit=outer_report["retailer_profit"],
              outer_global_upper=outer_report["native_global_upper"],full_outer_residual=outer_report["max_normalized_violation"],
              method="original scalar contract (21) and explicit price-demand ambiguity probabilities for (3)/(4) at its recovered Q")
        if d["ambiguity_support"].get("solver_coordinates")=="ordered_demand_cdf_v1":
            n=inner["variables"]
            details.update(variables=n,constraints=n+2,inner_cdf_variables=n-1,inner_cdf_monotonicity_rows=n-2,
                original_moment_rows_in_cdf_coordinates=2,original_terminal_probability=1,
                method="One original retail contract and one ordered demand CDF subject to nondecreasing probabilities and two demand moments. All six price/demand moments and the unrestricted worst-case bound are checked on the submitted law.")
        return dict(passed=inner["passed"],state="feasible" if inner["passed"] else "rejected",check_completed=True,
                    optimization_executed=False,details=details)
    except (KeyError,ValueError,TypeError,OverflowError) as exc:
        return dict(passed=False,state="format_error",check_completed=False,optimization_executed=False,error=str(exc))

def solve_demand_cdf(axes,capacity,limit):
    """Minimize original expected gross revenue over distribution functions on ordered demand."""
    import gurobipy as gp
    import numpy as np

    order=np.argsort(axes["demand"])
    count=len(order)
    cuts=count-1
    # F_j = Pr(D <= d_j). At the highest support point F is 1 by definition.
    # Summation by parts gives E[f] = f_last + sum_j (f_j-f_{j+1}) F_j.
    y=axes["y"][order]
    gross=(axes["price"]*np.minimum(capacity,axes["demand"]))[order]
    first=-np.diff(y)
    second=-np.diff(y*y)
    obj=-np.diff(gross)
    # Edge rows j=0..cuts-2 enforce F_j <= F_{j+1}; the last two
    # equalities impose the standardized first and second demand moments.
    columns=np.arange(cuts,dtype=np.int32)
    lengths=np.full(cuts,4,dtype=np.int32)
    lengths[[0,-1]]=3
    pointers=np.empty(cuts+1,dtype=np.int32)
    pointers[0]=0
    np.cumsum(lengths,out=pointers[1:])
    indices=np.empty(pointers[-1],dtype=np.int32)
    coefficients=np.empty(pointers[-1])
    starts,ends=pointers[:-1],pointers[1:]
    indices[starts[1:]],coefficients[starts[1:]]=columns[:-1],-1.
    own_edges=starts[:-1]+(columns[:-1]>0)
    indices[own_edges],coefficients[own_edges]=columns[:-1],1.
    indices[ends-2],coefficients[ends-2]=cuts-1,first
    indices[ends-1],coefficients[ends-1]=cuts,second
    rhs=np.append(np.zeros(cuts-1),[-y[-1],1-y[-1]**2])
    senses=np.full(cuts+1,b"<")
    senses[-2:]=b"="
    positions=np.empty(count,dtype=np.int32)
    positions[order]=np.arange(count,dtype=np.int32)
    contacts=positions[-2:]
    basis_atoms=[*contacts,contacts[0]+1]
    if len(set(basis_atoms))!=3 or min(basis_atoms)<1 or max(basis_atoms)>=cuts:
        basis_atoms=[*contacts,positions[-3]]
    with gp.Env(params={"OutputFlag":0}) as env,gp.loadModel(
        env=env,numvars=cuts,numconstrs=cuts+1,modelsense=gp.GRB.MINIMIZE,
        obj=obj,ub=np.ones(cuts),constr_csc=(coefficients,indices,pointers),
        sense=senses,rhs=rhs
    ) as model:
        model.Params.OutputFlag=0
        model.Params.TimeLimit=limit
        model.Params.Threads=1
        model.Params.Method=0
        model.Params.Presolve=0
        model.Params.FeasibilityTol=1e-9
        model.Params.OptimalityTol=1e-9
        vb=np.zeros(cuts,dtype=np.int32)
        vb[0],vb[-1]=-1,-2
        cb=np.full(cuts+1,-1,dtype=np.int32)
        cb[np.asarray(basis_atoms)-1]=0
        model.setAttr("VBasis",vb)
        model.setAttr("CBasis",cb)
        model.optimize()
        if model.Status!=gp.GRB.OPTIMAL:
            raise ValueError(f"Demand CDF LP status {model.Status}")
        cdf=np.asarray(model.getAttr("X"))
        p=np.empty(count)
        p[order]=np.diff(cdf,prepend=0.,append=1.)
        native=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                    raw_status=model.Status,runtime_seconds=model.Runtime,objective=model.ObjVal+gross[-1],
                    nonzeros=model.NumNZs,simplex_iterations=model.IterCount,
                    peak_allocated_GB=model.MaxMemUsed,moment_rows=2,ordered_cdf_rows=cuts-1,
                    formulation="ordered demand CDF; terminal CDF is fixed to one and excluded")
        return p,native

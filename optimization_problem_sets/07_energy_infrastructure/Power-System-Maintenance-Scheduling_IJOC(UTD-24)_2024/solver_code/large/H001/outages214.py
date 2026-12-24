"""A stochastic maintenance master with nonzero allowances for two failure classes."""
from itertools import product
import numpy as np
from scipy import sparse
from core import csc_model




def success(probs,allowed,denominator):
    # Coefficients of the Poisson-binomial generating polynomial, truncated
    # above the allowed number of failures. All values are exact integers.
    coeffs=[1]+[0]*allowed
    for probability in probs:
        p=int(probability)
        coeffs=[v*(denominator-p)+(coeffs[i-1]*p if i else 0) for i,v in enumerate(coeffs)]
    return sum(coeffs)


def risk_table(d,a):
    T,H,G,D=(d[k] for k in ("periods","components","generators","probability_denominator"))
    p=a["risk"]
    parts=[]
    for start,stop,limit in ((0,G,d["generator_failure_limit"]),(G,H,d["line_failure_limit"])):
        parts.append([success([p[h,t] for h,t in enumerate(epochs,start)],limit,D)
                      for epochs in product(range(T),repeat=stop-start)])
    joint=np.multiply.outer(np.asarray(parts[0],dtype=object),np.asarray(parts[1],dtype=object))
    return np.array(joint*100<d["required_reliability_percent"]*D**H,dtype=bool).reshape((T,)*H)


def minimal_failures(d,a):
    forbidden=risk_table(d,a);minimal=forbidden.copy()
    for h in range(forbidden.ndim):
        key=[slice(None)]*forbidden.ndim;earlier=key.copy()
        key[h]=slice(1,None);earlier[h]=slice(0,-1)
        minimal[tuple(key)]&=~forbidden[tuple(earlier)]
    return np.argwhere(minimal)


def structure(d,a):
    r=risk_table(d,a)
    return dict(nonzero_tolerated_outages=0<d["generator_failure_limit"]<d["generators"] and
                0<d["line_failure_limit"]<d["components"]-d["generators"],binding_probability=bool(r.any() and not r.all()),
                increasing_asset_failure_risk=bool(np.all(np.diff(a["risk"].astype(int),axis=1)>0)),
                overlapping_recourse_actions=bool(np.all(a["loss"]>0) and np.all(a["reserve"]>0)
                    and np.unique(a["asset"]).size==d["components"]),
                genuinely_different_emergency_scenarios=bool(np.ptp(a["loss"])>0 and np.ptp(a["reserve"])>0))


def assemble(d,a):
    H,T,K=d["components"],d["periods"],d["scenarios"];Z=T+1
    cover=minimal_failures(d,a);F=len(cover)
    rows=H+F+2*K;cols=H*Z+K
    rr=[np.repeat(np.arange(H,dtype=np.int32),Z)];cc=[np.arange(H*Z,dtype=np.int32)];vv=[np.ones(H*Z)]
    rhs=np.zeros(rows);rhs[:H]=1
    for k,fail in enumerate(cover):
        # Monotone failure probabilities permit one exact row per minimal
        # excluded schedule. Defer inherits probability of the final period.
        h,t=np.nonzero((np.arange(Z)[None,:]>=fail[:,None]) & (fail[:,None]>0))
        rr.append(np.full(len(h),H+k,dtype=np.int32));cc.append((h*Z+t).astype(np.int32));vv.append(np.ones(len(h)))
        rhs[H+k]=np.count_nonzero(fail)-1
    scenario=np.arange(K,dtype=np.int32)
    for f in range(2):
        off=H+F+f*K
        rr.append(scenario+off);cc.append(scenario+H*Z);vv.append(-np.ones(K))
        for i in range(2):
            rr.append(scenario+off);cc.append(a["asset"][:,f,i].astype(np.int32)*Z+a["period"][:,f,i])
            vv.append(a["loss"][:,f,i])
        rhs[off:off+K]=a["reserve"][:,f]
    A=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(rows,cols))
    obj=np.r_[a["scheduled_cost"].ravel(),np.full(K,1/K)]
    return A,obj,np.r_[np.full(H,b"="),np.full(rows-H,b"<")],rhs,np.r_[np.full(H*Z,b"B"),np.full(K,b"C")],np.r_[np.ones(H*Z),np.full(K,np.inf)]


def build(env,d,a):
    model=csc_model(env,*assemble(d,a))
    def read(x):
        border=d["components"]*(d["periods"]+1)
        return dict(selection=x[:border].reshape(d["components"],-1),reserve_cost=x[border:])
    return model,None,read


def emergency(a,when):
    same=when[a["asset"]]==a["period"]
    required=(same*a["loss"]).sum(axis=2,dtype=np.int32)-a["reserve"]
    return np.maximum(0,required.max(axis=1))


def verify(d,a,sol):
    H,T=d["components"],d["periods"];x=np.asarray(sol["selection"]);th=np.asarray(sol["reserve_cost"])
    if x.shape!=(H,T+1) or th.shape!=(d["scenarios"],) or not np.isfinite(x).all() or not np.isfinite(th).all():
        return dict(passed=False,objective=0)
    when=x.argmax(axis=1);ideal=np.eye(T+1)[when]
    error=float(np.max(abs(x-ideal)));D=d["probability_denominator"];G=d["generators"]
    probs=a["risk"][np.arange(H),np.minimum(when,T-1)]
    g=success(probs[:G],d["generator_failure_limit"],D);l=success(probs[G:],d["line_failure_limit"],D)
    scenario=emergency(a,when);violation=float(np.max(scenario-th,initial=0))
    return dict(passed=bool(error<1e-5 and violation<1e-5 and g*l*100>=d["required_reliability_percent"]*D**H),
                objective=float(np.sum(a["scheduled_cost"]*x)+np.mean(th)),minimum_recourse_objective_for_chosen_schedule=float(a["scheduled_cost"][np.arange(H),when].sum()+scenario.mean()),
                exact_joint_reliability_numerator=str(g*l),exact_joint_reliability_denominator=str(D**H),
                selection_error=error,max_recourse_shortfall=violation)

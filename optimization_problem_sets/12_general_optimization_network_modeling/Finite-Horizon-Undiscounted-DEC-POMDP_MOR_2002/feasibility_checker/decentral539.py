"""P0539 registered large-instance feasibility checks."""

import numpy as np

def histories(T):
    left=right=np.zeros(1,dtype=np.int32)
    for _ in range(T):
        yield left,right
        left=(2*left[:,None]+np.array([0,0,1,1],dtype=np.int32)).ravel()
        right=(2*right[:,None]+np.array([0,1,0,1],dtype=np.int32)).ravel()

def evaluate(d,a,policy):
    S,T=d["states"],d["horizon"];mass=np.zeros((1,S));mass[0,d["initial_state"]]=1.;value=0.;peak=0.
    for t,(left,right) in enumerate(histories(T)):
        ordinal=(1<<t)-1;choices=2*policy[0,ordinal+left]+policy[1,ordinal+right]
        peak=max(peak,abs(float(mass.sum())-1));later=np.zeros((4*len(left),S)) if t+1<T else None
        for joint in range(4):
            index=np.flatnonzero(choices==joint)
            if not len(index):continue
            for s in range(S):
                source=mass[index,s]
                for j,sp in enumerate(a["successor"][s,joint]):
                    flow=source*int(a["transition"][s,joint,j])/d["transition_denominator"]
                    value+=float(flow.sum())*int(a["reward"][s,joint,j])
                    if later is not None:
                        for z in range(4):
                            later[4*index+z,sp]+=flow*(int(a["observation"][s,joint,j,z])/d["observation_denominator"])
        mass=later
    return value,peak

def verify(d,a,sol):
    v=np.asarray(sol["private_policy"]);N=(1<<d["horizon"])-1
    if v.shape!=(2,N) or not np.isfinite(v).all() or np.any(v<-.00001) or np.any(v>1.00001):return dict(passed=False,objective=0)
    dispatch=np.rint(v).astype(np.int32);value,peak=evaluate(d,a,dispatch)
    return dict(passed=bool(np.max(abs(v-dispatch))<1e-5 and peak<1e-10),objective=value,
                total_probability_error=peak,local_decision_histories=2*N)

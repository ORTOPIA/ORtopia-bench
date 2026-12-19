import numpy as np
from fractions import Fraction

def paths(x):
    rng=np.random.Generator(np.random.PCG64(x["seed"]));m=np.array(x["maxima"])
    raw=rng.integers(0,m+1,size=(x["extra_histories"],len(m))).astype(np.int16)
    raw[rng.integers(0,2,len(raw)).astype(bool)]=m
    return np.vstack((np.asarray(x["original_history"],dtype=np.int16),raw))

def counts(raw):
    s=np.unique(raw,axis=0)
    different=np.zeros(len(s)-1,dtype=bool)
    n=0
    for col in s.T:
        different|=np.diff(col)!=0
        n+=1+int(different.sum())
    return n

def make_instance(base,instance_id,seed,target):
    p=base["parameters"];n=p["n"]
    x=dict(id=instance_id,seed=seed,target=target,maxima=p["duration_maxima"],u=p["underage_rates"],o=p["overage_rates"],
           original_history=p["duration_observations"],extra_histories=max(100,4*target//n))
    while True:
        prefixes=counts(paths(x))
        if prefixes>=target:break
        x["extra_histories"]*=2
    x.update(variables=n+prefixes,constraints=prefixes)
    return x

def objective(data,frequency,A,u,o):
    completion=np.zeros(len(data),dtype=np.int32);cost=0
    for i,col in enumerate(data.T):
        completion=np.maximum(completion,A[i])+col
        gap=A[i+1]-completion
        cost+=int(np.dot(frequency,np.maximum(u[i]*gap,-o[i]*gap)))
    return cost

def direction(data,frequency,A,u,o):
    n=len(u);K=1<<(n+1);N=int(frequency.sum())
    coeff=np.zeros(n+1,dtype=np.int64);weight=np.zeros(K,dtype=np.int64)
    comp=np.zeros(len(data),dtype=np.int32);active=np.ones(len(data),dtype=np.int32)
    for i,col in enumerate(data.T):
        arrival=comp+col;bit=1<<(i+1)
        active=np.where(arrival>A[i+1],active,np.where(arrival<A[i+1],bit,active|bit))
        comp=np.maximum(arrival,A[i+1]);g=u[i]+o[i]-(u[i+1] if i+1<n else 0)
        assert g>=0
        weight[:]+=g*np.bincount(active,weights=frequency,minlength=K).astype(np.int64)
        coeff[i]-=N*u[i];coeff[i+1]+=N*(u[i]-g)
    total=int(weight.sum());linear=np.zeros(K,dtype=np.int64)
    for j in range(n+1):
        step=1<<j;v=weight.reshape(-1,2*step);v[:,step:]+=v[:,:step]
        linear[step:2*step]=linear[:step]+coeff[j]
    derivative=total-weight[::-1]+linear
    subset=int(np.argmin(derivative))
    return [(subset>>j&1)-(subset&1) for j in range(n+1)],int(derivative[subset])

def advance(x,history):
    data,freq=np.unique(paths(x),axis=0,return_counts=True)
    u=x["u"];o=x["o"];A=np.r_[0,np.cumsum(x["maxima"])].astype(np.int64)
    value=objective(data,freq,A,u,o)
    for it in range(2000):
        d,g=direction(data,freq,A,u,o)
        if g==0:break
        assert g<0
        d=np.array(d);step=1
        next_value=objective(data,freq,A+d,u,o)
        assert next_value==value+g
        while True:
            new=objective(data,freq,A+2*step*d,u,o)
            if new>=next_value:break
            step*=2;next_value=new
        A+=step*d;value=next_value
    else:raise ValueError("Descent did not close")
    q=Fraction(value,int(freq.sum()))
    return dict(operation="finish",result=dict(value=float(q),sense="min",claim="finite_optimal",lower_bound=float(q),upper_bound=float(q),
       witness=dict(appointments=A.tolist(),empirical_exact=str(q),minimum_binary_direction=g,descent_iterations=it),
       proof="Waiting is the maximum of affine shifted appointment times. Its coefficient after telescoping is nonnegative. At the integer solution every binary-direction one-sided derivative is nonnegative (all subsets via subset sums). Threshold decomposition of any real direction gives a positive combination of these derivatives, since an active-set maximum commutes with threshold layers. Convexity certifies the global minimum, also for integer appointments."))


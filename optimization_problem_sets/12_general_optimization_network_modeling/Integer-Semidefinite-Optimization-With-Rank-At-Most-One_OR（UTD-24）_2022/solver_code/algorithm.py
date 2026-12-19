"""Integer rank-one PSD completion with a forest of measurements and a frustrated preference cycle."""
import numpy as np
def make_instance(base,instance_id,seed,target):
    p=base["parameters"]
    width=3+(len(p["A"])+seed)%6
    groups=(target+2*width-2)//(2*width-1)+1
    n=width*groups
    return dict(id=instance_id,target=target,order=n,block=width,groups=groups,
                seed=seed,offset=1+sum(abs(int(t)) for t in p["b"])%31,
                variables=n*(n+1)//2,constraints=2*n-groups)

def data(x):
    n,g,w=x["order"],x["groups"],x["block"]
    a=np.random.Generator(np.random.PCG64(x["seed"]))
    magnitudes=a.integers(1,5+x["offset"]%5,n,dtype=np.int64).reshape(g,w)
    measured_signs=2*a.integers(0,2,(g,w-1),dtype=np.int64)-1
    weights=a.integers(1,50+x["offset"],g,dtype=np.int64)*(2*a.integers(0,2,g,dtype=np.int64)-1)
    diagonal=a.integers(-4,6,n,dtype=np.int64).reshape(g,w)
    return magnitudes,measured_signs,weights,diagonal

def advance(instance,history):
    m,e,c,d=data(instance)
    # X=vv^T. Measured products fix signs inside each component.
    tail=np.prod(e,axis=1)
    coeff=c*tail*m[:,-1]*np.roll(m[:,0],-1)
    preferred=np.where(coeff>0,-1,1)
    if np.count_nonzero(preferred<0)%2:
        preferred[np.argmin(np.abs(coeff))]*=-1
    s=np.ones(len(c),dtype=np.int64)
    s[1:]=np.cumprod(preferred[:-1])
    value=int((d*m*m).sum()+np.dot(coeff,s*np.roll(s,-1)))
    bits=np.packbits((s<0).astype(np.uint8)).tobytes().hex()
    return dict(operation="finish",result=dict(value=value,sense="min",claim="original_optimal",
        lower_bound=value,upper_bound=value,witness=dict(negative_group_signs_hex=bits),
        proof="All diagonals are positive squares. Rank-one PSD factorization and the measured tree products leave one sign per component. The product of cycle edge signs is +1. If preferred edge signs have odd parity, changing a minimum-weight edge is necessary and sufficient."))


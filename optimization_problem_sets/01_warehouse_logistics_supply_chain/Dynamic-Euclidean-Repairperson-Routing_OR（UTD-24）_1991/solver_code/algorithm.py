from fractions import Fraction as F
from itertools import permutations
from math import comb,isqrt
import hashlib
import numpy as np
P=list(permutations(range(3)))
def make_instance(base,instance_id,seed,target):
    p=base["parameters"];verts=p["service_region"]["vertices"]
    side=F(str(verts[2][0]));assert verts==[[0,0],[side,0],[side,side],[0,side]]
    s=2
    while comb(s*s,3)+(s*s)*(s*s-1)<target:s+=1
    m=s*s;law=p["service_time_law"]
    mean=sum(F(str(w))*F(str(d)) for w,d in zip(law["probabilities"],law["support"]))
    # Use the actual exact equiprobable categorical law for registered supports with nonterminating masses.
    assert len(set(law["probabilities"]))==1
    mean=sum(F(str(d)) for d in law["support"])/len(law["support"])
    return dict(id=instance_id,target=target,seed=seed,grid=s,m=m,side=str(side),arrival_rate=str(F(str(p["arrival_rate"]))),
                service_support=law["support"],service_mean=str(mean),precision=1<<20,
                constraints=comb(m,3)+m*(m-1),variables=6*comb(m,3)+3*m*(m-1),
                arrivals="Three successive Poisson arrivals; only at the third arrival do all three positions become visible together for dispatch. The horizon ends upon their service; later customers are outside the horizon.")
def dist(x):
    s=x["grid"];m=s*s;f=x["precision"]
    pos=np.array([(2*i+1,2*j+1) for i in range(s) for j in range(s)])
    def ticks(i):
        n=int(i)*f*f;q=isqrt(n);return q+int(q*q!=n)
    table=np.array([ticks(z) for z in range(8*s*s+1)],dtype=np.int64)
    d=pos[:,None,:]-pos[None,:,:]
    return table[(d*d).sum(axis=2)],table[((pos-s)**2).sum(axis=1)]
def dispatch(x,known):
    D,O=dist(x)
    return list(min(permutations(known),key=lambda p:(3*O[p[0]]+2*D[p[0],p[1]]+D[p[1],p[2]],p)))
def advance(x,history):
    D,O=dist(x);m=x["m"];total=0;dig=hashlib.sha256()
    for i in range(m):
        j,k=np.triu_indices(m-i);j+=i;k+=i
        labels=[np.full(len(j),i),j,k]
        values=np.array([3*O[labels[a]]+2*D[labels[a],labels[b]]+D[labels[b],labels[c]] for a,b,c in P])
        order=np.argmin(values,axis=0)
        multi=np.where((i==j)&(j==k),1,np.where((i==j)|(j==k),3,6))
        total+=int(np.dot(multi,np.min(values,axis=0)));dig.update(order.astype(np.uint8).tobytes())
    obj=1/F(x["arrival_rate"])+2*F(x["service_mean"])+F(total,3*m**3)*F(x["side"])/(2*x["grid"]*x["precision"])
    return dict(operation="finish",result=dict(value=float(obj),sense="min",claim="finite_optimal",lower_bound=float(obj),upper_bound=float(obj),
        witness=dict(policy="dispatch(instance, known_cells): choose the lexicographically first order attaining the least 3*d(depot,i)+2*d(i,j)+d(j,k).",policy_sha256=dig.hexdigest(),exact=str(obj)),
        proof="Once three arrivals are observed every service order is feasible. The six route scores exhaust all permutations; repeated locations are combined. Pre-dispatch waiting and mean service contribute the same amount regardless of order."))


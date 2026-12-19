import hashlib
from fractions import Fraction as F
from itertools import permutations
from math import comb,isqrt
import numpy as np
def verify(x,p,history):
    s=x["grid"];m=s*s;factor=x["precision"]
    a,b=np.divmod(np.arange(m),s)
    def dyadic(z):return np.array([isqrt(int(y)*factor*factor-1)+1 if y else 0 for y in z],dtype=np.int64)
    squared=4*((a[:,None]-a)**2+(b[:,None]-b)**2)
    LUT=dyadic(range(8*s*s+1));d=LUT[squared];origin=LUT[(2*a+1-s)**2+(2*b+1-s)**2]
    digest=hashlib.sha256();running=0;mass=0;nr=nv=0
    for i in range(m):
        row=[];indices=[]
        for j in range(i,m):
            k=np.arange(j,m);idx=[np.full(len(k),i),np.full(len(k),j),k]
            orders=list(permutations(range(3)))
            costs=[]
            for u,v,w in orders:
                first=origin[idx[u]];second=first+d[idx[u],idx[v]]
                costs.append(first+second+second+d[idx[v],idx[w]])
            values=np.asarray(costs);choice=np.argmin(values,axis=0)
            multiplicity=np.where((k==j)&(j==i),1,np.where((k==j)|(j==i),3,6))
            mass+=int(multiplicity.sum())
            nr+=int(np.count_nonzero(multiplicity>1));nv+=int(multiplicity[multiplicity>1].sum())
            running+=int(np.dot(multiplicity,values[choice,np.arange(len(k))]))
            digest.update(choice.astype(np.uint8).tobytes())
    q=F(running,3*mass)*F(x["side"])/(2*s*factor)+2*sum(F(str(t)) for t in x["service_support"])/len(x["service_support"])+1/F(x["arrival_rate"])
    good=(mass==m**3 and nr==x["constraints"] and nv==x["variables"] and digest.hexdigest()==p["witness"]["policy_sha256"]
          and q==F(p["witness"]["exact"]) and p["claim"]=="finite_optimal" and float(q)==p["value"]==p["lower_bound"]==p["upper_bound"])
    return dict(passed=bool(good),issues=[] if good else ["Routing order, arrival-weighted cost or roster mismatch"],variables=nv,constraints=nr,value=float(q))


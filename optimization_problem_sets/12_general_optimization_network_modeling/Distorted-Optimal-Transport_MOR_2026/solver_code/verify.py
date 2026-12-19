import numpy as np
from fractions import Fraction
def baseline_verify(x,p,history):
    n=x["n"];idx=np.arange(n,dtype=np.int64)
    def distortion(t):
        return np.where(t<=n//2,2*t*(n-t),n*n-2*t*(n-t))
    if x["kind"]=="uniform_midpoints":
        v=np.array(p["witness"]["permutation"]);valid=np.array_equal(np.sort(v),idx)
        cost=Fraction(sum(int(distortion(np.count_nonzero(idx+v+1>k))) for k in range(2*n-1)),n**3)
        nv,nr=n*n,2*n-1
        ok=valid and p["claim"]=="feasible" and p["lower_bound"]==.8 and float(cost)==p["upper_bound"]
    else:
        high=x["high"];w=p["witness"];start=w["first_full"];width=w["full_columns"]
        nv,nr=2*n,n+1
        mask=(idx>=start)&(idx<start+width)
        # Integrate the tail directly between the ordered low/high outcomes of each column.
        tails=n-1-idx;der=distortion(tails+1)-distortion(tails)
        ok=(mask.sum()==high and width==high and der[mask].max()<=der[~mask].min())
        gaps=np.asarray(x["gaps"])[idx%len(x["gaps"])]
        gaps[-1]=x["step"]
        val=x["first"]*n*n
        for j in range(0,n,32768):
            sl=slice(j,j+32768)
            val+=int(np.sum((gaps[sl]-x["step"])*distortion(tails[sl])+x["step"]*distortion(tails[sl]+mask[sl])))
        cost=Fraction(val,n*n)
        ok=ok and p["claim"]=="finite_optimal" and p["lower_bound"]==float(cost)==p["upper_bound"]
    ok=bool(ok and Fraction(p["witness"]["cost_exact"])==cost and p["value"]==float(cost) and nv==x["variables"] and nr==x["constraints"])
    return dict(passed=ok,issues=[] if ok else ["Marginal, distortion integral, or exchange certificate mismatch"],value=float(cost),variables=nv,constraints=nr)


def verify(x,p,history):
    if x["kind"]!="uniform_midpoints" or x["n"]%2:
        return baseline_verify(x,p,history)
    from fractions import Fraction as Q
    n=x["n"];half=Q(1,2)
    def dist(t):
        return 2*t-2*t*t if t<=half else 1-2*t+2*t*t
    u=[Q(n-(i//2),n) for i in range(1,2*n)]
    def upper_min(m,total):
        # Solve the sorted-prefix relaxation independently, by locating its water level.
        remaining=total
        for j in range(m):
            level=remaining/(m-j)
            if level>=u[j]:
                if level<half or level>1:return None
                return sum(dist(v) for v in u[:j])+(m-j)*dist(level)
            remaining-=u[j]
        if remaining==0 and min(u[:m])>=half:return sum(dist(v) for v in u[:m])
        return None
    candidates=[]
    for m in range(n,3*n//2+1):
        for residual in (Q(0),half):
            v=upper_min(m,Q(n)-residual)
            if v is not None:candidates.append((v+dist(residual))/n)
    lower=min(candidates)
    perm=p["witness"]["permutation"]
    if sorted(perm)!=list(range(n)):return {"passed":False,"issues":["marginals"]}
    sums=[i+j+1 for i,j in enumerate(perm)]
    exact=sum(dist(Q(sum(v>=i for v in sums),n)) for i in range(1,2*n))/n
    cut=p["witness"]["cut"]
    ok=(len(perm)==n and 0<=cut<=n//2 and perm==list(range(cut))+list(range(n-1,cut-1,-1)) and
        exact==lower and Q(p["witness"]["cost_exact"])==exact and p["claim"]=="finite_optimal" and
        p["sense"]=="min" and p["value"]==p["lower_bound"]==p["upper_bound"]==float(exact) and
        x["variables"]==n*n and x["constraints"]==2*n-1)
    return dict(passed=ok,issues=[] if ok else ["Primal or relaxed optimum mismatch"],value=float(exact),variables=n*n,constraints=2*n-1)


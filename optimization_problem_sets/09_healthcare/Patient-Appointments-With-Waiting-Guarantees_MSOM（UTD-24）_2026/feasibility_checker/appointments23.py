"""P0023 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,sol):
    n,k,L,M=(d[z] for z in ("patients","showups","horizon","big_m"));N=n+1;late=n-k
    P,Y,A,D,O,J,U=(np.asarray(sol[z]) for z in ("assignment","attend","appointment","idle","overtime","breakpoint","epigraph"))
    if any(x.shape!=sh or not np.isfinite(x).all() for x,sh in ((P,(n,n)),(Y,(N,n)),(A,(N,)),(D,(N,N)),(O,(N,)),(J,(k+1,n)),(U,(1,)))):
        return dict(passed=False,objective=0.)
    perm=P.argmax(axis=1);att=Y>.5;br=J.astype(int);c=a["price"];p=a["duration"][perm];w=a["wait"][perm]
    if len(set(perm))!=n or np.any(att.sum(axis=1)!=k) or np.any(br<np.arange(n)) or np.any(br>n) or np.max(abs(J-br))>1.e-6:
        return dict(passed=False,objective=float(U[0]))
    error=max(0.,abs(P-np.eye(n)[perm]).max(),abs(Y.astype(float)-att).max(),abs(att.sum(axis=1)-k).max(),
              abs(A[0]),abs(A[-1]-L),-A.min(),-O.min(),-D.min(),(D[:,:n-1].sum(axis=1)-L).max())
    for s in range(N):
        if (s<late and att[s,:s].any()) or (s>=late and not att[s,s:].all()):error=max(error,1.)
        curr=0.;score=p if s<late else c[br[s-late]]*p
        error=max(error,float(score[att[s]].max()-score[~att[s]].min()))
        for i in range(n):
            error=max(error,A[i]-curr-D[s,i],abs(A[i]-curr)-M)
            curr=max(A[i],curr)+p[i]*att[s,i]
        error=max(error,A[-1]-curr-D[s,-1])
        if s<n:error=max(error,A[s]+p[s:]@att[s,s:]-L-O[s])
        if s>=late:
            for i,b in enumerate(br[s-late]):
                if b<n:error=max(error,1./M-D[s,b],D[s,i:b].sum())
        error=max(error,float(c[1:s+1]@D[s,1:s+1]+d["overtime_cost"]*O[s]-U[0]))
    for i in range(n):
        for l in range(i):
            largest=np.sort(p[l:i])[::-1][:k-1].sum()
            error=max(error,float(A[l]+largest-A[i]-w[i]))
    return dict(passed=bool(error<=1e-5),objective=float(U[0]),maximum_source_violation=float(error),different_showup_patterns=int(len(np.unique(att,axis=0))))

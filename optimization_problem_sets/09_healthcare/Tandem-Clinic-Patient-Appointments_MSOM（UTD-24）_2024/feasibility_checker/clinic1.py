"""P0001 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    A=s['appointments'];S=s['starts'];F=s['finish'];p=a['duration'];T=a['hours']
    R=np.broadcast_to(A,S.shape).copy();V=R.copy()
    prev_s=S[:,:,:-1]+p[:,:,:-1];prev_k=S[:,:-1,:]+p[:,:-1,:]
    R[:,:,1:]=np.maximum(R[:,:,1:],prev_s)
    V[:,1:,:]=np.maximum(V[:,1:,:],prev_k)
    waits=S-R;idles=S-V
    leisure=R[:,:,1:]-prev_s;available=V[:,1:,:]-prev_k
    tol=2e-5
    ok=(abs(A[0,0])<=tol and np.min(A)>=-tol and np.all(A<=T+tol) and np.all(np.diff(A,axis=0)>=-tol)
        and np.all(np.diff(A,axis=1)>=-tol) and waits.min()>=-tol and idles.min()>=-tol
        and np.all(F>=T-tol) and np.all(F>=S[:,-1,:]+p[:,-1,:]-tol))
    value=((waits*a['wait'][None,:,None]).sum()+(leisure*a['leisure'][None,:,None]).sum()
           +(idles*a['idle'][None,None,:]).sum()+(available*a['recover'][None,None,:]).sum()+((F-T)*a['overtime']).sum())/len(p)
    return dict(passed=bool(ok),objective=float(value))

import json,math
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter
c=json.loads(Path('instance.json').read_bytes())
def write(name,a):Path(name).write_text(json.dumps(a,allow_nan=False))
def emit(lo,hi,method,**d):
    assert lo<=hi and math.isfinite(lo) and math.isfinite(hi)
    write('solution.json',dict(lower_bound=lo,upper_bound=hi,method=method,**d))

import numpy as np
from scipy.optimize import minimize
import validate_control as check
n=c['steps'];theta=c['theta'];dt=c['dt_us']
assert c['eta']==c['alpha']==.5 and c['weights']=={'blue':.5,'red':.5}
seed=np.array(json.loads(Path('seed.json').read_bytes()),float)
profiles=[[(math.pi*dt*(d+c['laser_offset_MHz']),-math.pi*dt*f/1000.)for d,f in c['scenarios'][name]]for name in ('blue','red')]
def evolve(a,profile,output=False):
    w,i,j,h=1.,0.,0.,0.;history=[(w,i,j,h)]
    for u,(z,b)in zip(a,profile):
        x=u*b
        w,i,j,h=w-x*i-z*h,i+x*w-z*j,j+z*i-x*h,h+z*w+x*j
        history.append((w,i,j,h))
    loss=1-abs(i);p,q,r,s=0.,(-1. if i>0 else 1.),0.,0.
    grad=np.empty(n)
    for t in range(n-1,-1,-1):
        w,i,j,h=history[t];z,b=profile[t];x=a[t]*b
        grad[t]=b*(-p*i+q*w-r*h+s*j)
        p,q,r,s=p+x*q+z*s,q-x*p+z*r,r-z*q+x*s,s-z*p-x*r
    return loss,grad,[[[w,-h],[-j,-i],[j,-i],[w,h]]for w,i,j,h in history] if output else None
best=math.inf
def fun(a,smooth):
    global best,chosen
    (l,G,_),(r,H,_)=[evolve(a,u)for u in profiles];e=math.hypot(l-r,smooth)
    pen=theta*np.sum((1-a)**2)
    raw=.25*(l+r)+.5*max(l,r)+pen
    if raw<best:best=raw;chosen=a.copy()
    return .5*(l+r)+.25*e+pen,.5*(G+H)+.25*(l-r)/e*(G-H)+2*theta*(a-1)
rng=np.random.default_rng(56)
for trial in (seed,np.clip(seed+rng.normal(0,.04,n),0,1),np.ones(n)):
    for smoothing in (1.e-3,1.e-5,1.e-8,1.e-11):
        trial=minimize(fun,trial,args=(smoothing,),method='L-BFGS-B',jac=True,bounds=[(0,1)]*n,options={'maxiter':210,'ftol':1.e-15,'gtol':1.e-12}).x
L={};states={}
for name,q in zip(('blue','red'),profiles):
    L[name],_,states[name]=evolve(chosen,q,True)
z=min(L.values());loss=max(L.values());r={k:v-z for k,v in L.items()}
a=dict(control=chosen.tolist(),loss=L,states=states,F_C=loss,F_L=float(np.sum((1-chosen)**2)),zeta=z,r=r,objective=best)
write('solution.json',a)
lo,hi=check.enclosure(check.load('instance.json'),check.load('solution.json'))
a.update(method='adjoint box optimization with exact waveform enclosure',lower_bound=None,upper_bound=str(hi))
write('solution.json',a)

# Global control bound. At each sign combination use arbitrary supporting
# weights lambda and 1-lambda in [.25,.75] for the absolute terminal
# fidelities, and a tangent underestimating the quadratic effort. The
# resulting maximization is multiaffine in the controls: its maximum on
# the box is attained at 0/1 endpoints. Cost-to-go is majorized by a
# sequence of quadratic forms in the two four-dimensional states and
# a homogeneous scalar. For each endpoint subtract nonnegative
# multiples of the two known norm slacks. The remaining matrices are
# certified PSD independently with integer arithmetic.
import scipy.linalg as sla
import os,time
I,J=np.triu_indices(9);F0=np.sqrt(1.+(I!=J).astype(float))
def pack(A):return A[...,I,J]*F0
def unpack(x):
    a=np.zeros(x.shape[:-1]+(9,9));a[...,I,J]=x/F0;a[...,J,I]=x/F0
    return a
def congr(A): # svec(A.T P A) w.r.t. svec(P)
    ii=I[:,None];jj=J[:,None]
    return (A[...,I,ii]*A[...,J,jj]+A[...,J,ii]*A[...,I,jj])*(F0[:,None]*F0[None,:]*.5)
def mat(z,x):
    return np.array([[1.,-x,0.,-z],[x,1.,-z,0.],[0.,z,1.,-x],[z,0.,x,1.]])
def maps(profiles,tangent,theta):
    N=len(tangent);A=np.zeros((N,2,9,9));A[:,:,0,0]=1.
    rr=np.ones((N+1,2))
    for k in range(N):
        for h,j in enumerate([1,5]):
            z,b=profiles[h][k];rr[k+1,h]=rr[k,h]*(1+z*z+b*b)
            for m in [0,1]:A[k,m,j:j+4,j:j+4]=mat(z,m*b)
    H=np.zeros((N,2,9,9));H[:,:,0,0]=rr[:-1]
    H[:,0,1:5,1:5]=-np.eye(4);H[:,1,5:,5:]=-np.eye(4)
    pen=theta*((1.-tangent[:,None])**2-2.*(1.-tangent[:,None])*(np.arange(2)-tangent[:,None]))
    return A,H,pen
def pd(Z):
    # Fraction-free elimination. Every leading principal determinant
    # must be strictly positive; no floating eigenvalue is trusted.
    z=Z.tolist();prior=1
    for i in range(9):
        d=z[i][i]
        if d<=0:return False
        for j in range(i+1,9):
            for k in range(i+1,9):
                z[j][k]=(z[j][k]*d-z[j][i]*z[i][k])//prior
        prior=d
    return True
def certify(data,signs,tangent,A,P,mus,lam,tag):
    import validate_control as validator
    N=data['steps'];S=10**12;L=S**3
    quant=lambda x:np.rint(x*S).astype(np.int64).astype(object)
    Aq=quant(A);Pq=quant(P);M=quant(np.maximum(mus,0))
    mu=max(S//4,min(3*S//4,round(lam*S)))
    Pq[-1]=0
    # Ensure integer exact terminal coefficients at even scale.
    mu-=mu%2
    for j,w,sign in [(2,mu,signs[0]),(6,S-mu,signs[1])]:Pq[-1,0,j]=Pq[-1,j,0]=sign*(w//2)
    X=np.zeros_like(Pq[:-1]);base=Pq[0][[0,1,5]][:,[0,1,5]].sum()
    R=[S,S];corr=0;deltas=[];guards=[]
    for t in range(N):
        cost=0
        x=F(round(float(tangent[t])*S),S)
        bump=[];risk=[]
        for b in range(2):
            Q=Pq[t]*(S*S)-Aq[t,b].T@Pq[t+1]@Aq[t,b]
            pen=data['theta']*((1-x)**2-2*(1-x)*(b-x))
            Q[0,0]+=int(pen*L//1)
            for i,h in enumerate((1,5)):
                Q[0,0]-=M[t,b,i]*R[i]*S
                for j in range(h,h+4):Q[j,j]+=M[t,b,i]*S*S
            # A differs from its rounded value by at most 2/S in
            # operator norm (one rounded drift and one drive, blockwise).
            # ||A||,||Aq|| <2; ||P||<=9 times its largest absolute entry.
            err=72*int(np.max(abs(Pq[t+1])))*S
            B=float(np.linalg.eigvalsh(np.asarray(Q,dtype=float)/float(L))[0])
            delta=max(1,math.ceil((-B+1.e-12)*L))
            while not pd(Q+np.eye(9,dtype=int).astype(object)*int(delta)):delta*=2
            bump.append(int(delta));risk.append(err)
            cost=max(cost,int(delta)+err)
        corr+=cost*(S+sum(R));deltas.append(bump);guards.append(risk)
        for i,name in enumerate(('blue','red')):
            d,f=data['scenarios'][name][t];dt=data['dt_us'];b=1+4*i
            for z,v in [(dt*(d+data['laser_offset_MHz']),Aq[t,1,b+3,b]),(-dt*f/1000,Aq[t,1,b+1,b])]:
                assert abs(z*validator.PI-F(v,S))+abs(z)*validator.PI_ERROR<=F(1,S)
            growth=S*S+(abs(Aq[t,1,b+3,b])+1)**2+(abs(Aq[t,1,b+1,b])+1)**2
            assert growth<4*S*S
            R[i]=(R[i]*growth+S*S-1)//(S*S)
    lb=1-F(int(base),S)-F(int(corr),L*S)
    if tag:
        np.savez_compressed('majorant_'+tag+'.npz',matrix=np.array(Pq,dtype=np.int64),mult=np.array(M,dtype=np.int64),
                            lag=np.array(tangent),weight=mu,signs=signs)
    return lb
def major(profiles,tangent,theta,data,signs,deadline,epochs=135):
    A,H,pen=maps(profiles,tangent,theta)
    N=len(tangent);K=49
    G=congr(A)
    R=pack(H)
    J=np.zeros((N,2,45,K))
    J[:,:,:,:45]=np.eye(45)
    J[:,0,:,45:47]=-R.transpose(0,2,1)
    J[:,1,:,47:49]=-R.transpose(0,2,1)
    T=np.zeros((2,9,9))
    for h,i in enumerate([2,6]):T[h,0,i]=T[h,i,0]=.5*signs[h]
    slope=pack(T[0]-T[1])
    x=np.zeros((N,K));x[:,45:]=1.e-4
    x[:,:45]=pack(np.eye(9))[None,:]*(1.+.002*np.arange(N,0,-1))[:,None];r=.5
    initial=np.array([1.,1.,0.,0.,0.,1.,0.,0.,0.])
    goal=pack(np.outer(initial,initial))
    off=K*N
    # Lower block-banded Newton system, with a scalar terminal block.
    i,j=np.tril_indices(K)
    pos=np.arange(N)[:,None]*K+j
    o=np.arange(N-1)[:,None]*K+np.tile(np.arange(K),45)
    v=K+np.repeat(np.arange(45),K)-np.tile(np.arange(K),45)
    def evaluate(x,r):
        P=unpack(np.vstack((x[:,:45],pack(T[1])+r*slope)))
        Q=P[:-1,None]-A.swapaxes(-1,-2)@P[1:,None]@A
        Q-=np.einsum('tsm,tmij->tsij',x[:,45:].reshape(N,2,2),H)
        Q[:,:,0,0]+=pen
        return Q,P
    tau=3.e-6;reg=1.e-7
    best=-math.inf;witness=None
    B=np.zeros((2*K,off+1),order='F')
    for it in range(epochs):
        if time.monotonic()>deadline-4:break
        Q,P=evaluate(x,r)
        inv=np.linalg.inv(Q)
        inv=.5*(inv+inv.swapaxes(-1,-2))
        U=pack(inv)
        grad=np.zeros((N,K));grad[0,:45]=goal
        grad-=tau*np.einsum('tsij,tsi->tj',J,U)
        t=tau*np.einsum('tsij,tsi->tj',G,U)
        grad[1:,:45]+=t[:-1]
        grad[:,45:]-=tau/x[:,45:]
        grad+=reg*x
        gr=t[-1]@slope+tau*(1/(.75-r)-1/(r-.25))
        rot=congr(inv)*tau
        left=J.swapaxes(-1,-2)@rot
        diag=(left@J).sum(axis=1)
        diag[:,np.arange(45,49),np.arange(45,49)]+=tau/(x[:,45:]**2)
        cross=-(left@G).sum(axis=1)
        tail=(G.swapaxes(-1,-2)@rot@G).sum(axis=1)
        diag[1:,:45,:45]+=tail[:-1]
        diag[:,np.arange(K),np.arange(K)]+=reg
        B[i-j,pos]=diag[:,i,j]
        B[v,o]=cross[:-1].transpose(0,2,1).reshape(N-1,-1)
        B[K-np.arange(K),off-K+np.arange(K)]=cross[-1]@slope
        B[0,off]=slope@tail[-1]@slope+tau*((.75-r)**-2+(r-.25)**-2)
        g=np.r_[grad.reshape(-1),gr]
        eps=max(1.e-11,float(B[0].max())*1.e-15)
        for attempt in range(12):
            try:
                z=sla.solveh_banded(B,-g,lower=True,check_finite=False)
                break
            except np.linalg.LinAlgError:
                B[0]+=eps;eps*=10
        else:break
        dx=z[:-1].reshape(N,K);dr=z[-1]
        dd=float(g@z)
        step=1.
        directions=np.r_[dx[:,45:].reshape(-1)/x[:,45:].reshape(-1),dr/(r-.25),-dr/(.75-r)]
        if directions.min()<0:step=min(step,-.995/directions.min())
        dQ=evaluate(dx,dr)[0]-evaluate(np.zeros_like(x),0.)[0]
        L=np.linalg.inv(np.linalg.cholesky(Q))
        eig=np.linalg.eigvalsh(L@dQ@L.swapaxes(-1,-2))
        if eig.min()<0:step=min(step,-.995/eig.min())
        change=dx[0,:45]@goal
        while step>1.e-11:
            loss=change*step-tau*(np.log1p(step*eig).sum()+np.log1p(step*directions).sum())+reg*step*(np.sum(x*dx)+step*np.sum(dx*dx)*.5)
            if loss<=.015*step*dd:break
            step*=.5
        x+=step*dx;r+=step*dr
        lb=1.-goal@x[0,:45]
        if lb>best:best=lb;witness=x.copy(),float(r)
        if it%10==0:print('dual',signs,it,'barrier',tau,'support',r,'lower',lb,'step',step,'decrement',-dd,flush=True)
        if -dd<tau*.5 or (it>10 and step>.80 and -dd<tau*max(2,N*.1)):
            if tau<=1.e-8:break
            tau*=.25
        if step<1.e-10:break
    x,r=witness
    return certify(data,signs,tangent,A,evaluate(x,r)[1],x[:,45:].reshape(N,2,2),r,''.join('p'if s>0 else'm'for s in signs))



try:
    import itertools
    data=check.load('instance.json')
    t_end=time.monotonic()+max(10.,float(os.environ['DEADLINE'])-time.time()-10.)
    vals=[]
    for b,signs in enumerate(itertools.product((-1,1),repeat=2)):
        til=time.monotonic()+(t_end-time.monotonic())/(4-b)
        val=major(profiles,chosen,theta,data,signs,til,epochs=220)
        vals.append(val)
        print('certified sign',signs,float(val),flush=True)
    assert min(vals)<=hi
    a.update(lower_bound=str(min(vals)),sign_bounds=[str(v)for v in vals],
        method='Euler adjoint continuous control and four signed terminal quadratic majorants. Integer residual certificates using rational drift brackets and fraction-free positivity tests.')
    write('solution.json',a)
except Exception:
    import traceback;traceback.print_exc()

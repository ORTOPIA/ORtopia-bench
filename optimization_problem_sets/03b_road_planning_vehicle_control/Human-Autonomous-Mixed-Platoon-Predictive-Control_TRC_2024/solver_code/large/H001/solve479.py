from freeze import *
from scipy.linalg import eigh_tridiagonal
import mixed479 as m

@njit
def project(p):
    N,M=p.shape;Val=np.empty(N);mass=np.empty(N,np.int32)
    for j in range(M):
        n=0
        for i in range(N):
            v=p[i,j];w=1
            while n and v*mass[n-1]>Val[n-1]*w:
                n-=1;w+=mass[n];v+=Val[n]
            Val[n]=v;mass[n]=w;n+=1
        k=0
        for i in range(n):
            a=max(0., Val[i]/mass[i])
            for l in range(mass[i]):
                p[k,j]=a;k+=1
    return p

@njit
def trisol(R,U):
    for i in range(R.shape[0]):
        for j in range(1,R.shape[1]):R[i,j]+=U[i,j-1]*25*R[i,j-1]
        R[i,-1]*=U[i,-1]
        for j in range(R.shape[1]-2,-1,-1):
            R[i,j]=(R[i,j]+25*R[i,j+1])*U[i,j]
    return R

def loss(x):
    return 32*np.sum(np.diff(x,axis=0)**2)+12*np.sum((x[1:,0]-a['reference']/64)**2)+25*np.sum(np.diff(x[1:],axis=1)**2)

def close(x,boost=0.):
    # Projection via cumulative sums left to right or right to left
    y=x.copy();y[1:,-1]+=boost
    cum=np.cumsum(y[:-1],axis=0)
    off=np.r_[0,np.cumsum(-np.diff(a['position'])/64-80)]
    W=cum-off
    fw=np.minimum.accumulate(W,axis=1);bw=np.maximum.accumulate(W[:,::-1],axis=1)[:,::-1]
    y[:-1]=np.diff(bw+off,axis=0,prepend=0.)
    z=x.copy();z[:-1]=np.diff(fw+off,axis=0,prepend=0.)
    return y,z
def run(nit):
    n=d['horizon'];mm=d['platoon_size'];diag=np.full(n,2.);diag[-1]=1
    vals,U=eigh_tridiagonal(diag,-np.ones(n-1))
    bd=np.full(mm,50.);bd[0]=37;bd[-1]=25
    inv=bd[None,:]+vals[:,None]*32.
    inv[:,0]=1/inv[:,0]
    for j in range(1,mm):inv[:,j]=1/(inv[:,j]-25**2*inv[:,j-1])
    V=a['initial']/64
    RHS=np.outer(U[0]*32,V);RHS[:,0]+=12*(U.T@(a['reference']/64))
    X=np.zeros((n+1,mm));X[0]=V
    Y=np.zeros((n-1,mm-1));yprev=np.copy(Y)
    first=-np.diff(a['position'])/64-80-np.diff(V)
    f=np.zeros_like(RHS);start=time.monotonic()
    for i in range(nit+1):
        if i:W=Y+(i-1)/(i+2)*(Y-yprev)
        else:W=Y
        if i in (0,5,10,20,40,80,150,300,500,nit): W=Y
        f[:-1,:-1]=W/2
        f[:-1,-1]=0
        f[:-1,1:]-=W/2
        X[1:]=U@trisol(RHS+U.T@f,inv)
        grad=np.diff(X[1:-1],axis=1);grad[0]-=first
        if i in (0,5,10,20,40,80,150,300,500,nit):
            val=loss(X)
            print(i,int(time.monotonic()-start),val,'dual',val+np.sum(W*grad),'violation',np.cumsum(grad,axis=0).max(),'riskgap',m.risk(d,X[:,-1])[1].max()-655/256,flush=True)
            for boost in [0.,.0008,.01]:
                l,r=close(X,boost);print('close',boost,loss(l),loss(r),m.risk(d,l[:,-1])[1].max()-655/256,flush=True)
            if i>0:
                np.savez(out/'trial479.npz',X=X,Y=Y)
        if i==nit:break
        yprev,Y=Y,project(W+49.99*grad)
if __name__=='__main__':
    d,a,rec=read(479)
    run(int(sys.argv[1]))

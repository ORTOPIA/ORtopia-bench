from frozen import *
from numba import njit
from scipy.optimize import minimize
start=time.monotonic();pid='P0440'
desc,a,m=data(pid)
c=a['c'];U=a['U'];K=a['K']/U
al=a['alpha_b'];el=a['alpha_t'];g=a['warehouse'];j=a['portfolio']
R=a['stocks'];L=a['lines'];G=len(R)
@njit
def evalone(b,d,k,h,l,c,v):
    t=b+d;z=(k+.5*h*b*b)/(1-h*b)
    H=(t+z)*(1-t);D=1-4*H
    if D<=0 or t>=.5:return (0.,-100.)
    q=(1-math.sqrt(D))/2
    return q,k+t*(1-.5*t)-.5*((h-1)*b*b+l*d*d)-c*q-v*d
@njit
def find(K,al,el,C,V):
    N=len(K);out=np.zeros((7,N))
    for i in range(N):
        k,h,l,c,v=K[i],1+al[i],el[i],C[i],V[i]
        cap=(1-math.sqrt(max(0.,1-4*k)))/2
        cash=min(cap,max(0.,(1-c)*.5));val=cash*(1-cash-c)
        out[0,i]=cash;out[1,i]=val
        if k>=.25:continue
        b=d=0.
        for it in range(24):
            q,yy=evalone(b,d,k,h,l,c,v)
            t=b+d;z=(k+.5*h*b*b)/(1-h*b)
            u=1-2*q;zp=h*(b+z)/(1-h*b);zpp=h*(1+2*zp)/(1-h*b)
            qd=(1-2*t-z)/u;qb=qd+(1-t)*zp/u
            gb=1-t-(h-1)*b-c*qb;gd=1-t-l*d-c*qd-v
            if max(gb,gd,-b*gb,-d*gd)<2e-10:break
            Hbb=h+c*(2*qb*qb-2-2*zp+(1-t)*zpp)/u
            Hdd=1+l+c*(2*qd*qd-2)/u
            Hbd=1+c*(2*qd*qb-2-zp)/u
            det=Hbb*Hdd-Hbd*Hbd
            db=(gb*Hdd-gd*Hbd)/det
            dd=(gd*Hbb-gb*Hbd)/det
            if db<-b:
                db=-b;dd=(gd-Hbd*db)/Hdd
            if dd<-d:
                dd=-d;db=(gb-Hbd*dd)/Hbb
            if db<-b:db=-b;dd=max(-d,(gd-Hbd*db)/Hdd)
            gain=gb*db+gd*dd
            while True:
                B=max(0.,b+db);D=max(0.,d+dd)
                y=evalone(B,D,k,h,l,c,v)[1]
                if y>=yy+.01*gain-1e-15 or gain<1e-17:
                    if y>=yy-1e-14:b=B;d=D
                    break
                db*=.5;dd*=.5;gain*=.5
        q,yy=evalone(b,d,k,h,l,c,v)
        out[2,i]=q;out[3,i]=yy;out[4,i]=b;out[5,i]=d;out[6,i]=it
    return out
def f(l,sol=False):
    C=c+l[:G][g];V=l[G:][j]
    cash,cval,loan,lval,b,d,it=find(K,al,el,C,V)
    ext=(K<.25)&(lval>cval+1e-14)
    q=np.where(ext,loan,cash)
    z=np.where(ext,d,0)
    slack=np.r_[R-np.bincount(g,weights=U*q),L-np.bincount(j,weights=U*z)]
    obj=U@np.where(ext,lval,cval)+l@np.r_[R,L]
    if not sol:return obj,slack
    h=1+al;t=b+d
    zz=(K+.5*h*b*b)/(1-h*b);zp=h*(b+zz)/(1-h*b)
    u=1-2*loan
    qd=(1-2*t-zz)/u;qb=qd+(1-t)*zp/u
    gb=1-t-al*b-C*qb;gd=1-t-el*d-C*qd-V
    pen=np.maximum(0,np.maximum(gb,gd))*.5-gb*b-gd*d
    valid=h*(1+2*zp)*zz*(2+zz)-zp*zp
    print('penalty', U@np.where(K<.25,pen,0),'max',pen[K<.25].max(),'n',np.sum(pen[K<.25]>1e-5),'valid',valid.min(),'minimum u',u.min(),'slack',slack.min(),'value',obj,'costmargin',np.min((1-q[ext])/(1-t[ext])*(1-h[ext]*b[ext])-c[ext]),'v-slack',l@slack)
    return locals()
if __name__=='__main__':
    res=minimize(f,np.full(G*2,.1),method='L-BFGS-B',jac=True,bounds=[(0,None)]*(2*G),options={'maxiter':75,'ftol':2e-13,'gtol':1e-8,'maxcor':10})
    print(res.message,res.nit)
    info=f(res.x,True)
    path=D/pid;path.mkdir(exist_ok=True)
    np.save(path/'multipliers.npy',res.x)

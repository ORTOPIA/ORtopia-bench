from cert440 import *
lo=lambda x:np.nextafter(x,-np.inf)
hi=lambda x:np.nextafter(x,np.inf)
class I:
    def __init__(self,l,h=None):
        self.l=l;self.h=l if h is None else h
    def __getitem__(self,x):return I(self.l[x],self.h[x])
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,b):
        b=iv(b);return I(lo(self.l+b.l),hi(self.h+b.h))
    __radd__=__add__
    def __sub__(self,b):return self+-iv(b)
    def __rsub__(self,b):return iv(b)+-self
    def __mul__(self,b):
        b=iv(b)
        m0,m1,m2,m3=self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h
        return I(lo(np.minimum(np.minimum(m0,m1),np.minimum(m2,m3))),hi(np.maximum(np.maximum(m0,m1),np.maximum(m2,m3))))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=iv(b);assert np.min(b.l)>0
        return self*I(lo(1/b.h),hi(1/b.l))
def iv(x):return x if isinstance(x,I) else I(x)
def sqrt(x):
    assert np.min(x.l)>0
    return I(lo(np.sqrt(x.l)),hi(np.sqrt(x.h)))
def pos(x):return I(np.maximum(x.l,0),np.maximum(x.h,0))
def mini(x,y):return I(np.minimum(x.l,y.l),np.minimum(x.h,y.h))
path=D/pid;path.mkdir(exist_ok=True)
res=minimize(f,np.full(G*2,.1),method='L-BFGS-B',jac=True,bounds=[(0,None)]*(2*G),options={'maxiter':75,'ftol':2e-13,'gtol':1e-8,'maxcor':10})
l=res.x
np.save(path/'multipliers.npy',l)
assert l.min()>=0
info=f(l,True)
# Cash branch optimal quantity. Both feasible components follow from symmetry.
k=I(a['K'])/U
assert np.all((k.l>.25)|(k.h<.25))
idx=k.h<.25;cc=I(c)+l[:G][g];v=I(l[G:][j]);h=I(al)+1
assert h.l.min()>1 and h.h.max()<2 and c.min()>0
cap=I(np.full(len(K),.5),np.full(len(K),.5));non=(1-sqrt(1-4*k[idx]))*.5
cap.l[idx]=non.l;cap.h[idx]=non.h
xc=mini(pos(1-cc)*.5,cap)
ub=(xc*(1-xc-cc)).h
def financed(b,d,idx):
    t=b+d;m=1-h[idx]*b;z=(k[idx]+.5*h[idx]*b*b)/m
    u=sqrt(1-4*(t+z)*(1-t))
    q=(1-u)*.5
    rev=k[idx]+t*(1-.5*t)-.5*(b*b*al[idx]+d*d*el[idx])
    return t,m,z,q,u,rev
b=I(info['b'][idx]);d=I(info['d'][idx])
assert b.l.min()>=0 and d.l.min()>=0
t,M,z,q,u,rev=financed(b,d,idx)
assert t.h.max()<.5
zp=h[idx]*(b+z)/M
valid=h[idx]*(1+2*zp)*z*(2+z)-zp*zp
assert valid.l.min()>0
qd=(1-2*t-z)/u;qb=qd+(1-t)*zp/u
gb=1-t-b*al[idx]-cc[idx]*qb
gd=1-t-d*el[idx]-cc[idx]*qd-v[idx]
bound=rev-cc[idx]*q-v[idx]*d-gb*b-gd*d+I(.5*np.maximum(0,np.maximum(gb.h,gd.h)))
ub[idx]=np.maximum(ub[idx],bound.h)
assert len(U)<200000 and ub.min()>0
upper=math.ceil((np.sum(hi(ub*U))+np.sum(hi(l*np.r_[R,L])))*(1+2e-10)*1.e6)/1.e6
# Shrink financing in portfolios with credit overrun. Fix excess stock via cash markets.
ext=info['ext'];b=np.where(ext,info['b'],0)
d=np.where(ext,info['d'],0)
d*=np.minimum(1.,L/np.bincount(j,weights=d*U)*(1-1e-9))[j]
t=b+d;z=(K+.5*(1+al)*b*b)/(1-(1+al)*b)
q=np.where(ext,(1-np.sqrt(np.maximum(0,1-4*(t+z)*(1-t))))/2,info['cash']*(1-1e-10))
cash=~ext
ratio=(R*(1-1e-9)-np.bincount(g,weights=U*q*ext))/np.bincount(g,weights=U*q*cash)
assert ratio.min()>0
q[cash]*=np.minimum(1,ratio)[g[cash]]
B=(1-q)/(1-t);A=B*(1-(1+al)*b)
sol=dict(wc=A,wt=B,q=q,qc=q-d/B,qt=d/B,b=b,t=t,cash=cash.astype('f8'),bank=(ext&(d==0)).astype('f8'),trade=(ext&(d>0)).astype('f8'))
print(m.verify(desc,a,sol))
# Check exact responses derived from b,d, and the cash quantity.
t0,M,z,q0,u,rev=financed(I(b[ext]),I(d[ext]),ext)
bp=(1-q0)/(1-t0);ap=bp*M
assert np.all(ap.l>=c[ext]) and np.all(bp.h<=1)
assert np.all(q0.l>=t0.h) and np.all(q0.l>=(I(d[ext])/bp).h)
assert np.all(q[cash]>=0) and np.all((1-I(q[cash])).l>=c[cash])
assert np.all((I(q[cash])*(1-I(q[cash]))).h<=k.l[cash])
qhi=q.copy();qhi[ext]=q0.h
assert np.all(np.bincount(g,weights=hi(U*qhi))*(1+2e-10)<R)
assert np.all(np.bincount(j,weights=hi(U*d))*(1+2e-10)<L)
pay=(I(q)*(1-I(q)-c)).l
pay[ext]=(rev-q0*c[ext]).l
assert pay.min()>0
lower=math.floor(np.sum(lo(U*pay))*(1-2e-10)*1e6)/1e6
assert lower<=upper and (upper-lower)/upper<.01
write(pid,dict(method='Common financing equation and certified supporting planes on the two-dimensional response domain',iterations=int(res.nit),lower=lower,upper=upper,relative_gap_upper=(upper-lower)/upper,minimum_support_determinant_test=float(valid.l.min()),sha_multipliers=sha((path/'multipliers.npy').read_bytes()),seconds=time.monotonic()-start),sol)

from frozen101 import *
from iv import *
import subsidies441 as m
pid='P0441';d,a=load(pid)
A=a['A'];B=a['B'];c=a['cost'];g=a['territory'];j=a['depot']
C=a['area_funds'];D=a['storage'];budget=d['national_budget'];G=len(C)
dest=folder(pid);f=dest/'lambda.npy'
if f.exists():x=np.load(f)
else:x=np.load(here.parent/'proof101/small'/pid/'multipliers.npy')
I=x>0;mask=np.ix_(I,I);n=len(x)
def model(lam,hess=True):
 mu=lam[0]+lam[1+g];nu=lam[G+1+j]
 w=IV(A)/B;assert (w.l>2*c).all()
 y0=(3-(1+8*c/w).sqrt())/4
 h=1.5+4.5*mu*w;f=1-nu+mu*(w-c)
 t=2*f/(h+(h*h-16*mu*w*f).sqrt())
 y=t.min(.5).max(y0);q=2*A*y*y;r=(c-w*(1-y)*(1-2*y)).max(0).min(c)
 cost=q*r
 T=cat(IV(budget)-isum(cost),C-agg(cost,g,G),D-agg(q,j,G))
 if not hess:return T,y,r
 J=4*A*y/(1.5+mu*w*(4.5-8*y))
 J=IV(np.where((t.l>y0.u)&(t.u<.5),J.l,0),np.where((t.u<y0.l)|(t.l>.5),0,J.u))
 bprime=r+w*y*(1.5-2*y)
 z=J*bprime*bprime;v=J*bprime
 H=np.zeros((2,n,n))
 for k,attr in enumerate(('l','u')):
  M=H[k];h=np.arange(G)+1;o=h+G
  M[0,0]=getattr(isum(z),attr)
  M[0,h]=M[h,0]=M[h,h]=getattr(agg(z,g,G),attr)
  M[0,o]=M[o,0]=getattr(agg(v,j,G),attr)
  M[o,o]=getattr(agg(J,j,G),attr)
  M[1:G+1,G+1:]=getattr(agg(v,g*G+j,G*G),attr).reshape(G,G)
  M[G+1:,1:G+1]=M[1:G+1,G+1:].T
 return T,IV(H[0][mask],H[1][mask]),y
if not f.exists():
 for k in range(4):
  t,h,y=model(IV(x))
  print(t.mid()[~I].min(),t.mag()[I].max())
  x[I]-=np.linalg.solve(h.mid(),t.mid()[I])
 np.save(f,x)
eps=1.e-9
T,ym,rm=model(IV(x),False)
L=IV(np.where(I,lo(x-eps),0),np.where(I,hi(x+eps),0))
slack,H,y=model(L)
proof=check_box(x,I,eps,slack.l[~I],T[I],H)
# Dual value at center plus possible movement. Lipschitz dual gradient over box.
q=2*A*ym*ym;v=isum(q*(1-ym))+isum(T*x)
err=float((slack.mag()[I]*eps).sum()*1.01)
vl=float(lo(v.l-err));vu=float(hi(v.u+err))
print(vl,vu)
assert vu-vl<0.00001
p,q,s,w=m.response(a,rm.mid())
sol=dict(rate=rm.mid(),price=p,quantity=q,sales=s,bill=w)
save(pid,d,a,sol,dict(proved=True,lower=vl,upper=vu,proof=proof,lambda_sha=sha(f.read_bytes())))

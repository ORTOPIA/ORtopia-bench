from util import *
import network39 as m
from numba import njit
pid='P0039'
d,a=load(pid)
L,R,u1,v1,b1=[np.concatenate(z) for z in zip(*m.resource_pairs(d,a))]
u,v,b=[np.rint(x*100).astype('i8')for x in (u1,v1,b1)]
U=np.load('active39.npz')
active=U['active'];x0=U['x'];N=len(x0)
_,_,k,z,H=m.coefficients(a)
# Enclose exact economic coefficients via outward IEEE arithmetic, including pi
lo=lambda x:np.nextafter(x,-np.inf)
hi=lambda x:np.nextafter(x,np.inf)
M=a['zones'].astype('f8')
def coef(rd,opp):
 hh=np.zeros(16);zz=np.zeros(16)
 for i in range(1,16):
  hh[i]=rd(hh[i-1]+rd(1/opp(np.sqrt(float(i)))))
  zz[i]=rd(zz[i-1]+rd(np.sqrt(float(i))))
 return hh[M.astype('i4')],zz[M.astype('i4')]
def bound(rd,opp):
 h,j=coef(rd,opp);h0=coef(opp,rd)[0]
 lam=rd(a['intensity']/100.);cost=rd(a['margin']/100.);alpha=rd(a['speed_cost']/100.)
 Aval=rd(rd(rd(2*lam*cost)*h)/opp(np.sqrt(M)))
 Bval=rd(rd(rd(2*lam*alpha)*rd(2*j-h0))/opp(M*opp(np.sqrt(M))))
 return Aval,Bval
A0,B0=bound(lo,hi);A1,B1=bound(hi,lo)
def coef2(rd,opp,A,B):
 r=rd(A/opp(5*B))
 return rd(rd(4*A/5)*rd(np.sqrt(rd(np.sqrt(rd(rd(np.pi)*r))))))
H0=coef2(lo,hi,A0,B1).ravel();H1=coef2(hi,lo,A1,B0).ravel()
assert np.all((H0<=H.ravel())&(H.ravel()<=H1)) and np.all(k>0)
@njit
def forest(N,L,R,mask):
 deg=np.zeros(N,np.int32);adj=np.zeros((N,6),np.int32)
 for e in range(len(L)):
  if not mask[e]:continue
  for i in (L[e],R[e]):
   assert deg[i]<6
   adj[i,deg[i]]=e;deg[i]+=1
 parents=np.full(N,-1,np.int32);order=np.empty(N,np.int32)
 offsets=np.empty(N+1,np.int32);cycles=np.full(N,-1,np.int32);C=0;pt=0
 for i in range(N):
  if parents[i]!=-1:continue
  parents[i]=-2;offsets[C]=pt;order[pt]=i;j=pt;pt+=1
  while j<pt:
   w=order[j];j+=1
   for k in range(deg[w]):
    e=adj[w,k];q=L[e]+R[e]-w
    if parents[q]==-1:
     parents[q]=e;order[pt]=q;pt+=1
    elif parents[q]!=e and parents[w]!=e:
     assert cycles[C]==-1 or cycles[C]==e
     cycles[C]=e
  C+=1
 offsets[C]=pt
 return parents,order,offsets[:C+1],cycles[:C]
P,O,IX,C=forest(N,L,R,active)
assert np.max(np.diff(IX))<=50
# Unicyclic components: determine x exactly using a single extra edge
xseed=x0.copy();Yseed=np.zeros(len(C))
for ci in np.flatnonzero(C>=0):
 ids=O[IX[ci]:IX[ci+1]];edges=np.r_[P[ids[1:]],C[ci]]
 affine={ids[0]:(F(0),F(1))}
 for i in ids[1:]:
  e=P[i];j=L[e]+R[e]-i
  f,h=(u[e],v[e])if i==L[e]else(v[e],u[e])
  ai,bi=affine[j];affine[i]=((int(b[e])-int(h)*ai)/int(f),-int(h)*bi/int(f))
 e=C[ci];p,r=affine[L[e]];s,t=affine[R[e]]
 root=(int(b[e])-int(u[e])*p-int(v[e])*s)/(int(u[e])*r+int(v[e])*t)
 for i in ids:xseed[i]=float(affine[i][0]+affine[i][1]*root)
 M=np.zeros((len(ids),len(ids)))
 for j,e in enumerate(edges):
  M[j,np.where(ids==L[e])[0][0]]=u[e];M[j,np.where(ids==R[e])[0][0]]=v[e]
 price=np.linalg.solve(M.T,.75*H.ravel()[ids]/xseed[ids]**.25-2*k.ravel()[ids]*xseed[ids])
 Yseed[ci]=price[-1];assert min(price)>0
@njit
def lm(x):return np.nextafter(x,-np.inf)
@njit
def hp(x):return np.nextafter(x,np.inf)
@njit
def residual(n,begin,finish,cycle,O,P,L,R,u,v,b,xseed,H0,H1,k,xx,yy,yout,rootlo,roothi,ylo,yhi,slo,shi,record):
 z=O[begin];xx[z]=rootlo;yy[z]=roothi
 for pos in range(begin+1,finish):
  i=O[pos];e=P[i];j=L[e]+R[e]-i
  f,h=(u[e],v[e])if i==L[e]else(v[e],u[e])
  xx[i]=lm(lm(b[e]-hp(h*yy[j]))/f)
  yy[i]=hp(hp(b[e]-lm(h*xx[j]))/f)
 for pos in range(begin,finish):
  i=O[pos];assert 0<xx[i]<=yy[i]
  slo[i]=lm(lm(lm(.75*H0[i])/hp(np.sqrt(hp(np.sqrt(yy[i])))))-hp(2*hp(k[i])*yy[i]))
  shi[i]=hp(hp(hp(.75*H1[i])/lm(np.sqrt(lm(np.sqrt(xx[i])))))-lm(2*lm(k[i])*xx[i]))
 if cycle>=0:
  for m,h in ((L[cycle],u[cycle]),(R[cycle],v[cycle])):
   slo[m]=lm(slo[m]-hp(h*yhi));shi[m]=hp(shi[m]-lm(h*ylo))
  if record:yout[cycle]=50*(ylo+yhi)
 low=1e30
 for pos in range(finish-1,begin,-1):
  i=O[pos];e=P[i];j=L[e]+R[e]-i
  f,h=(u[e],v[e])if i==L[e]else(v[e],u[e])
  left=lm(slo[i]/f);right=hp(shi[i]/f);low=min(low,left)
  slo[j]=lm(slo[j]-hp(h*right));shi[j]=hp(shi[j]-lm(h*left))
  if record:yout[e]=50*(right+left)
 return slo[z],shi[z],low
@njit
def verify(O,P,IX,C,L,R,u,v,b,xseed,Yseed,H0,H1,k):
 N=len(O);xx=np.empty(N);yy=np.empty(N)
 slo=np.empty(N);shi=np.empty(N);yout=np.zeros(len(L));minimum=1e20;failed=[]
 for j in range(len(C)):
  a,b0=IX[j],IX[j+1];e=C[j];z=O[a]
  passed=False
  for rad in (1.e-11,1.e-10,1.e-9,1.e-8,1.e-7):
   x1=xseed[z]-rad;x2=xseed[z]+rad;y1=0.;y2=0.
   if e>=0:
    x1=lm(xseed[z]);x2=hp(xseed[z]);y1=Yseed[j]-rad;y2=Yseed[j]+rad
    if y1<=0:continue
   l1,h1,_=residual(N,a,b0,e,O,P,L,R,u,v,b,xseed,H0,H1,k,xx,yy,yout,x1,x2 if e>=0 else x1,y1,y1,slo,shi,False)
   l2,h2,_=residual(N,a,b0,e,O,P,L,R,u,v,b,xseed,H0,H1,k,xx,yy,yout,x1 if e>=0 else x2,x2,y2,y2,slo,shi,False)
   if (h1<0<l2) or (h2<0<l1):
    l,h,pp=residual(N,a,b0,e,O,P,L,R,u,v,b,xseed,H0,H1,k,xx,yy,yout,x1,x2,y1,y2,slo,shi,True)
    if pp>0:
     passed=True;minimum=min(minimum,pp)
     if e>=0:minimum=min(minimum,y1)
     break
  if not passed:failed.append(j)
 return xx,yy,yout,minimum,failed
xx,yy,prices,minp,fail=verify(O,P,IX,C,L,R,u,v,b,xseed,Yseed,H0,H1,k.ravel())
print('components',len(C),sum(C>=0),'fail',len(fail),fail[:10],minp,flush=True)
if fail:
 for j in fail[:10]:print(O[IX[j]:IX[j+1]],C[j])
assert not fail
slack=lo(lo(b-hi(u*yy[L]))-hi(v*yy[R]))
assert min(slack[~active])>0
lower=lo(lo(H0*lo(np.sqrt(lo(np.sqrt(lo(lo(xx*xx)*xx))))))-hi(hi(k.ravel()*yy)*yy))
upper=hi(hi(H1*hi(np.sqrt(hi(np.sqrt(hi(hi(yy*yy)*yy))))))-lo(lo(k.ravel()*xx)*xx))
import math
lb=lo(math.fsum(lower));ub=hi(math.fsum(upper))
x=((xx+yy)/2).reshape(k.shape)
beta=np.pi/x;speed=np.sqrt(z/beta)
sol=dict(network=x,coverage=beta,speed=speed,resource_dual=prices,solver_optimal=np.array([0],dtype='i1'))
save(pid,d,a,sol,dict(lower=lb,upper=ub,exact=True,optimum_formula='Unique nonnegative root of the component stationarity system, with exact active capacities. The enclosed value is rounded outwards.',components=len(C),cycles=int(sum(C>=0)),max_size=int(max(np.diff(IX))),minimum_inactive_capacity_margin=float(min(slack[~active])),minimum_price=minp,seed_sha256=sha(Path('active39.npz').read_bytes())))


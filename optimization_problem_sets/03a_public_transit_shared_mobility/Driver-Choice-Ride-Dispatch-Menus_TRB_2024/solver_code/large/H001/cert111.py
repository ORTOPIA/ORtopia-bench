from frozen101 import *
from decimal import Decimal as D,getcontext,ROUND_CEILING
import math
pid='P0111'
d,a=load(pid)
u=a['utility'].astype(float);n,m=u.shape;dec=a['decline']
assert d['b']==2 and d['a']==5 and u.min()>0 and dec.min()>0
beta=np.load(here/'new111.npy',allow_pickle=False)
assert beta.shape==(m,) and 0<beta.min() and beta.max()<=1
order=np.argsort(-beta,kind='stable')
assert (np.diff(beta[order])<=0).all()
prices=np.r_[beta,0.]
C=getcontext();C.prec=48;C.rounding=ROUND_CEILING
bound=sum(1-x+x*x.ln().next_plus() for x in map(D,beta))
offset=str(bound)
hi=lambda x:np.nextafter(x,np.inf)
lo=lambda x:np.nextafter(x,-np.inf)
def ln_bound(x,y,dd):
 # log(1+x/(dd+y))=2 atanh(t), t=x/(2(dd+y)+x)
 t=hi(x/lo(2*lo(dd+y)+x))
 assert 0<=t.min() and t.max()<=.70
 t2=hi(t*t);s=0.
 for h in range(39,-1,-1):
  s=hi(hi(np.float64(1.)/(2*h+1))+hi(t2*s))
 # tail bounded above by 2 (71/100)^81/(81*(1-(71/100)^2)) < 1e-12
 return hi(2*hi(t*s)+1e-12)
assert 2*F(71,100)**81/(81*(1-F(71,100)**2)) < F(1,10**12)
cand=0; sizes=[]
for i,ui in enumerate(u):
 first=second=-1.;front=[]
 for j in order:
  v=ui[j]
  if v<=second:continue
  front.append(j)
  if v>first:second=first;first=v
  else:second=v
 front=np.array(front+[m])
 sizes.append(len(front)-1)
 j,k=np.triu_indices(len(front),1);j,k=front[j],front[k]
 uv=np.r_[ui,0.];x=uv[j];y=uv[k]
 vals=hi(hi(prices[j]*ln_bound(x,y,dec[i]))+hi(prices[k]*ln_bound(y,x,dec[i])))
 bound+=D(vals.max());cand+=len(vals)
print(bound,cand,max(sizes))
assert bound<D('295.855')
import dispatch111 as m
raw=(here/pid/'gpt-direct.json').read_bytes()
assert sha(raw)=='072d26b095d95d9d74de954e3600bad30d8bc97440db8da9ac8246826b68ccc7'
offers=np.array(json.loads(raw)['decisions']['offers']['data'])
assert offers.dtype.kind in 'iu' and offers.min()>=0 and offers.max()<n*u.shape[1]
rows,cols=np.divmod(offers,u.shape[1])
assert len(np.unique(offers))==len(offers) and np.bincount(rows).max()<=2 and np.bincount(cols).max()<=5
denom=list(map(F,dec));miss=[F(1)]*u.shape[1]
for i,j in zip(rows,cols):denom[i]+=F(u[i,j])
for i,j in zip(rows,cols):miss[j]*=1-F(u[i,j])/denom[i]
Q=1<<90
inc=F(sum(int((1-p)*Q)for p in miss),Q)
assert 0<(F(bound)-inc)*100<F(bound) and abs(float(inc)-jobs[pid]['best'])<1e-10
save(pid,d,a,dict(offers=offers),dict(lower=float(lo(float(inc))),upper=float(hi(float(bound))),proved=False,upper_decimal=str(bound),intercepts=offset,prices_sha256=sha((here/'new111.npy').read_bytes()),candidate_menus=cand,max_kept=max(sizes),historical_gap=(float(bound)-jobs[pid]['best'])/float(bound),decision_origin='GPT direct original frozen candidate',candidate_sha256=sha(raw),lower_exact=str(inc),max_exposure=int(np.bincount(cols).max()),offers=len(offers)))

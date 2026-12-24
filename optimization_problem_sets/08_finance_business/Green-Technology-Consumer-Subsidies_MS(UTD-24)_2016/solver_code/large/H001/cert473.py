from utils154 import *
import subsidy473 as model
pid='P0473';d,a=load(pid)
assert d['price_quantity_scale']==1<<20 and d['noise_scale']==32
n=d['markets']
mask_file=dr/'active473.npz'
if mask_file.is_file():
 with np.load(mask_file)as src:active=src['mask']
else:
 active=solution(pid)['dual_ticks']>0
 np.savez_compressed(mask_file,mask=active)
assert active.shape==(n,) and active.dtype==bool and n==1_000_003
q=1<<20;M=1<<42;eps=256;B=1<<76
cut=int(np.where(~active)[0][0])+1
rotate=lambda v:np.roll(v,-cut)
x=rotate(active);assert not x[-1]
idx=np.r_[0,np.where(~x)[0]+1];starts=idx[:-1];lengths=np.diff(idx)
assert lengths.max()<=100 and lengths.min()>=2
A,C,H,J,T=map(rotate,model.coefficients(a))
sgn=1-2*((np.arange(n)-np.repeat(starts,lengths))%2)
tot=np.r_[0,np.cumsum((-T*sgn*q).astype('i8'))[:-1]]
change=(tot-np.repeat(tot[starts],lengths))*sgn
shift=change/q
s0=np.add.reduceat((T/2-shift)*sgn,starts)/lengths
for j in range(7):
 sales=shift+sgn*np.repeat(s0,lengths)
 r,g,h=model.response(sales,A,C,H,J)
 s0-=np.add.reduceat(g*sgn,starts)/np.add.reduceat(h,starts)
XX=change*(M//q)+sgn*np.repeat(np.rint(s0*M).astype('i8'),lengths)
assert XX.min()>55*M and XX.max()<210*M
rhs=rotate(a['quota_ticks']).astype('i8')*(M//q)
sl=XX+np.roll(XX,-1)-rhs
assert not np.any(sl[x]) and sl[~x].min()>2*eps
ai=rotate(a['intercept_ticks']).tolist()
ci=rotate(a['unit_cost']).tolist()
at=rotate(a['shock_linear']).tolist()
bt=rotate(a['shock_quadratic']).tolist()
xx=XX.tolist();ends=idx.tolist()
lower=upper=0;minla=10**70;exist=10**80
for start,end in zip(ends,ends[1:]):
 dl=du=0;lamlo=lamhi=0
 for i in range(start,end):
  ci0=ci[i];c=ci0*M;A=ai[i]*(M//q);h=3*(at[i]+2*bt[i]);j=4*bt[i]
  assert 32*(A-c)>=12*(at[i]+bt[i])*M and 4*h+12*j<2*192*ci0 and 2*h<2*192*ci0
  v=xx[i];p=c+v
  assert c+2*(v-eps)-A>=0 and h>=j>0
  N=v*((c+2*v-A)*192*p**3+M*c*c*(h*p-j*c))
  val=(N*B)//(192*p**3*M*M)
  lower+=val;upper+=val+1
  def grad(y):
   P=c+y
   raw=(c-A+4*y)*192*P**4+M*c*c*(h*P*(P-2*y)-j*c*(P-3*y))
   return (raw*B)//(M*192*P**4)
  l=grad(v-eps);u=grad(v+eps)+1
  if (i-start)%2==0:dl+=l+1;du+=u-1
  else:dl-=u-1;du-=l+1
  lamlo,lamhi=l-lamhi,u-lamlo
  if i<end-1:minla=min(minla,lamlo)
 assert dl<0<du,(start,end,dl,du)
 exist=min(exist,-dl,du)
 # Total derivative over either side of the root bounded by endpoint derivatives.
 lower-=((-dl+du+2*(end-start))*eps+M-1)//M
assert minla>0
assert upper-lower<B//10**9
np.savez_compressed(dr/'roots473.npz',cut=cut,centers=XX[starts],length=lengths,den=M,rad=eps)
save_result(pid,float(np.nextafter(float(F(lower,B)),-np.inf)),float(np.nextafter(float(F(upper,B)),np.inf)),True,'覆盖环分链，连续严格凸目标逐链构造唯一根并用整数验证全部 KKT 条件','精确最优策略由链首方程唯一根与连续覆盖等式定义。导出的是最优值的向外舍入显示区间。',scale=B,lower_ticks=lower,upper_ticks=upper,chains=len(lengths),max_chain=max(lengths),inactive_minimum_slack=int(sl[~x].min()-2*eps),slack_den=M,minimum_lambda_num=minla,root_sign_margin_num=exist,roots_sha256=sha((dr/'roots473.npz').read_bytes()),active_sha256=sha(mask_file.read_bytes()),proof='proof.md')

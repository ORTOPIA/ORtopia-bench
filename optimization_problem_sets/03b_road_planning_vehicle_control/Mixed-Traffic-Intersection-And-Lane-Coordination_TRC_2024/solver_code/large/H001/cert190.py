from analyze190 import *
from junction190_verify import replay
@njit
def optimal(X,H,h,move,gaps,theta):
 out=H.copy()
 total=sum(theta[:4])
 for i in range(len(H)):
  j=i%4;p=j%2*4+j//2*2;start=0 if j<2 else theta[0]+theta[1]
  c=theta[p];b=theta[p+1]
  masks=prepare(i,move,gaps,H);top=100000;sol=-1
  for z in masks:
   first=start;second=start+c;v=0
   for l in range(16):
    t=(z>>l)&1;v+=8*t
    if t^H[i,l]:
     w=max(second,X[i,l]);second=w+h[i]
     if w>start+c+b:v=100000;break
    else:
     w=max(first,X[i,l])
     if j<2:
      if w>c-8:w=max(w,total)
     elif w>start+c:v=100000;break
     first=w+h[i]
    v+=w
   if v<top:sol=z;top=v
  if sol<0:print(i,j,c,b,first,second,X[i],H[i],h[i],len(masks))
  assert sol>=0
  for l in range(16):out[i,l]^=(sol>>l)&1
 return out
if __name__=='__main__':
 e=np.load('early190.npz');late=np.load('later190.npy')
 result,at=evaluate(e['A'],e['knots'],late)
 print('lb',result[:3])
 from limit190 import timing
 threshold=timing(X,H,h,move,gaps)
 assert np.max(np.min(threshold[:,80:],axis=1))==242
 assert 2*16*16384*501-X[2::4].sum()-X[3::4].sum()>1630*budget or (2*16*16384*501-X[2::4].sum()-X[3::4].sum())>1624*budget
 result=[(v,t,c)for v,t,c in result if t>=242]
 assert result[0][1:]==(242,308)and result[1][0]>1624*budget
 short=early(X,H,h,move,gaps,L,np.array([550]),242,242,80,95)
 one,two=[int(np.argmin(short[j,0,80:242-L[j,1]+1,242]))+80 for j in [0,1]]
 theta=np.array([one,242-one,154,154,two,242-two,154,154],dtype=np.int32)
 lb=int(short[0,0,one,242]+short[1,0,two,242]+late[0,154,308]+late[1,154,308]+242*2*16*16384-Xsum)
 print('exact lower',lb,lb/budget,theta,flush=True)
 policy=optimal(X,H,h,move,gaps,theta)
 val,valid,arrival=m.evaluate(d,a,(move,gaps),theta,policy,return_arrivals=True)
 assert valid.all()
 sol=dict(theta=theta,lanes=policy.astype('i1'),arrivals=arrival)
 orig=replay(d,a,sol);print(orig,flush=True)
 assert lb<=1624*budget;ub=orig['upper_ticks']
 print('inc',ub,ub-lb,flush=True)
 save(pid,d,a,sol,dict(lower=lb/budget,upper=ub/budget,exact=ub==lb,lower_ticks=lb,upper_ticks=ub,scale=budget,mandatory_barrier_floors=[A,B],barriers=[242,308],knots=e["knots"].tolist(),verification=orig),check=False)


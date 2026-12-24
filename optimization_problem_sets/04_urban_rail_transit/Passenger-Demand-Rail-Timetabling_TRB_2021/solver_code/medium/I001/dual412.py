"""Partial Lagrangian dual of the complete two-line boarding problem."""
import sys,os,json,time,math
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize
from metro_boarding import Timetable,check

def run(d,output,end):
 model=Timetable(d);S=model.S;T=model.T;lines=d['lines'];prob=model.prob
 assert len(lines)==2 and all(z['min_headway']==2==z['max_headway']for z in lines)
 assert min(prob)>=0 and d['mu']>0
 eps=d['epsilon'];tau=d['tau'];mu=d['mu']
 times=[np.arange(2,2*l['max_services']+1,2)for l in lines]
 cost=[l['service_cost']for l in lines]
 counts=[np.arange(l['min_services'],l['max_services']+1)for l in lines]
 assert all(t[-1]<=T for t in times)
 baseline=mu*(prob@(.5*tau*model.external+tau*model.wait+eps*model.external))
 avail=[np.ascontiguousarray(c[:,:,t-1],dtype=float)for c,t in zip(model.cumulative,times)]
 # The last potential train on each line may be absent. Its cumulative
 # boarding constraint continues to hold with no boarding on that train.
 nz=[a.size for a in avail]
 transfer={}
 for tr in model.transfer:
  assert tr['from_line']==0 and tr['to_line']==1
  s=tr['from_station'];i=tr['to_station'];q=Fraction(str(tr['ratio']))
  u=times[0]+lines[0]['offset'][s]-lines[0]['dwell'][s]+tr['walk']-lines[1]['offset'][i]
  transfer.setdefault(s,[]).append((i,q,np.searchsorted(times[1],u),tau*np.maximum(0,T-np.maximum(1,np.ceil(u)))+eps))
 plan=None;best=math.inf
 for k in counts[0]:
  for l in counts[1]:
   pl=[times[0][:k].tolist(),times[1][:l].tolist()];v,_=model.replay(pl)
   if v<best:best=v;plan=pl
 value,boarding=model.replay(plan,keep=True)
 cand=dict(objective_value=value,decision_values=dict(encoding='scenario_train_boardings_v1',departure_indices=plan,boarding=boarding))
 assert check(d,cand,model)['passed']
 Path('candidate.json').write_text(json.dumps(cand,default=lambda v:v.tolist(),separators=(',',':')))
 del boarding,cand
 def write(x):
  t=output.with_suffix('.part');t.write_text(json.dumps(dict(method='cumulative queue prices, full integer sequencing DP on each train, paired service counts',upper_bound=value,**x),allow_nan=False));t.replace(output)
 write({})
 records=[];high=-math.inf;start=time.monotonic()
 def dual(vec):
  nonlocal high
  if time.monotonic()>end:raise TimeoutError
  assert vec.min()>=0
  lam=[x.reshape(a.shape)for x,a in zip(np.split(vec,[nz[0]]),avail)]
  price=[x[:,:,::-1].cumsum(axis=-1)[:,:,::-1]for x in lam]
  slack=[a.copy()for a in avail]
  ub=sum(float(prob@((x*a).sum(axis=(1,2))))for x,a in zip(lam,avail));lower=baseline-mu*ub
  selected=[];scheduled=[]
  for l,line in enumerate(lines):
   K=len(times[l]);cap=line['capacity'];N=len(line['offset'])
   num,den=model.ratios[l]
   # incoming * ratio is rounded up by the original checker
   seats=np.arange(cap+1)[None,None,:]
   nx=np.full((S,K,cap+1),-1.e60);nx[:,:,0]=0
   parent=np.empty((N,S,K,cap+1),np.uint8)
   assert cap<255
   w=tau*(T-times[l])+eps
   for i in range(N-1,-1,-1):
    y=seats-(seats*num[:,i,None,None]+den[:,i,None,None]-1)//den[:,i,None,None]
    assert y.min()>=0 and y.max()<=cap
    gain=(w-price[l][:,i,:])[:,:,None]
    mat=nx+gain*seats
    suffix=np.maximum.accumulate(mat[:,:,::-1],axis=2)[:,:,::-1]
    opt=np.minimum.accumulate(np.where(mat==suffix,seats,cap)[:,:,::-1],axis=2)[:,:,::-1]
    nx=np.take_along_axis(suffix,y,axis=2)-gain*y
    parent[i]=np.take_along_axis(opt,y,axis=2)
    if l==0:
     for dst,q,beg,penalty in transfer.get(i,[]):
      credit=np.pad(price[1][:,dst,:],((0,0),(0,1)))[:,beg]-penalty
      nx+=credit[:,:,None]*(((seats-y)*q.numerator)//q.denominator)
   options=cost[l]*counts[l]-mu*(prob@nx[:,:,0]).cumsum()[counts[l]-1]
   n=counts[l][np.argmin(options)];selected.append(int(n));lower+=float(options.min())
   on=np.zeros((S,K),dtype=int)
   for i in range(N):
    alight=(on*num[:,i,None]+den[:,i,None]-1)//den[:,i,None]
    nxt=np.take_along_axis(parent[i],on[:,:,None],axis=2)[:,:,0].astype(int)
    nxt[:,n:]=0
    b=nxt-(on-alight);assert np.min(b)>=0
    slack[l][:,i,:]-=b.cumsum(axis=1)
    if l==0:
     for dst,q,beg,penalty in transfer.get(i,[]):
      flow=alight*q.numerator//q.denominator
      slack[1][:,dst,:]+=np.pad(flow.cumsum(axis=1),((0,0),(1,0)))[:,np.searchsorted(beg,np.arange(len(times[1])),side='right')]
    on=nxt
   assert on.max()==0
  # Error margin dominates summation error for the registered integer data.
  adjusted=lower-max(.01,abs(baseline)*1.e-10)
  if adjusted>high:
   assert adjusted<=value
   high=adjusted;records.append([len(records),float(high),selected])
   if len(records)<4 or len(records)%10==0:
    print(len(records),high,value,round(time.monotonic()-start,2),flush=True)
   np.save('queue-prices.npy',vec)
   write(dict(lower_bound=float(high),updates=len(records)))
  return -lower,np.concatenate([(mu*prob[:,None,None]*s).ravel()for s in slack])
 # Starting dual charges the waiting cost up to the next available train.
 x=np.concatenate([np.broadcast_to(np.r_[tau*np.diff(t),tau*(T-t[-1])+eps],a.shape).ravel() for t,a in zip(times,avail)])
 try:
  from scipy.optimize import Bounds
  s=minimize(dual,x,method='L-BFGS-B',jac=True,bounds=Bounds(0.,float(tau*T+eps)),options=dict(maxcor=5,maxiter=2600,ftol=1.e-14,gtol=1.e-9,maxls=36))
  print(s.message,flush=True)
 except TimeoutError:pass
 Path('history.json').write_text(json.dumps(records))
if __name__=='__main__':
 n,ip,op,b=sys.argv[1:]
 run(json.loads(Path(ip).read_bytes()),Path(op),float(os.environ['OR_UNTIL'])-32)


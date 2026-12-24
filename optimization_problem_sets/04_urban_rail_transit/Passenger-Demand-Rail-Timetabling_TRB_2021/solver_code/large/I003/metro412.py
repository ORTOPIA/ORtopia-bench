"""P0412 integer prefix envelopes and queue-feasible load recovery."""
import os,time,sys,json,math,hashlib
from pathlib import Path as P
from fractions import Fraction as F
import numpy as np
from metro_boarding import Timetable,check
def read(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.file_digest(P(p).open('rb'),'sha256').hexdigest()
def store(p,x):
 p=P(p);t=p.with_suffix('.tmp');t.write_text(json.dumps(x,allow_nan=False,separators=(',',':')));t.replace(p)
proof="""Fixed headways force departures at times 2, 4, ..., 2K. Alighting at the sole transfer station is at most ceil(11*7/20)=4. The transferred number equals floor(alighting/5)=0 on every admissible train. The lines therefore decouple. There is no terminal boarding.
Consider the prefix of t trains of one line and one scenario. If X passengers total are carried toward the next non-terminal station then the total alighting there cannot exceed
 f_t(X)=min(4t, X, floor((X+t)/2), floor((X+3t)/3)).
Each inequality follows by evaluating ceil(7x/20) for x=0,...,11 and summing. f_t is nondecreasing and each integer increment is either 0 or 1.
Let A denote cumulative prior alightings in this prefix and B total boardings through the preceding station. Given Q arrivals at the current station available up to the t-th departure, total boardings through the current station cannot exceed B'=min(B+Q,A+11t). Alightings through the next station are at most A'=A+f_t(B'-A), or A'=B' if the next station is the terminal. Both updates are nondecreasing in A and B: monotonicity in A at fixed B' follows from the unit increment property. Thus starting at A=B=0 and applying both upper updates bounds every feasible solution, including solutions that voluntarily leave seats vacant. Repeat separately for each t without requiring these prefix bounds to be attained simultaneously.
A seat filled on train t reduces waiting plus terminal penalty by w_t=tau*(T-2t)+epsilon. The weights are nonnegative and nonincreasing, so summation by parts bounds weighted total boardings by the weighted increments of the prefix upper bounds. Subtracting this amount from the all-unserved baseline gives a global lower bound. Optimize counts jointly over all scenarios with exactly the given probabilities, and add the two independent line minima. The upper bound uses a single common count for all scenarios on each line and explicitly replays every individual boarding."""
def derive(d,m):
 assert m.T==500 and m.S==16 and len(d['lines'])==2 and d['tau']==1 and d['epsilon']==8 and F(str(d['mu']))==F(1,10)
 assert len(m.transfer)==1 and all(x==1/16 for x in m.prob)
 tr=m.transfer[0];assert tr['from_line']==0 and tr['to_line']==1 and tr['from_station']==1 and F(str(tr['ratio']))==F(1,5)
 y=np.arange(12);a=(7*y+19)//20
 assert np.max(a)==4 and np.all((a<=y)&(2*a<=y+1)&(3*a<=y+3))
 avail=[];limits=[];weights=[];options=[]
 baseline=F(int((m.external*(1+2*d['epsilon'])+2*m.wait).sum()),2*m.S*10)
 for line,L in enumerate(d['lines']):
  K=L['max_services'];assert K==250 and L['min_headway']==L['max_headway']==2 and L['capacity']==11 and type(L['service_cost']) is int
  num,den=m.ratios[line]
  assert (num[:,:-1]*20==den[:,:-1]*7).all()and (num[:,-1]==den[:,-1]).all()
  Q=m.cumulative[line][:,:,1::2].copy();assert not Q[:,-1].any()
  avail.append(Q);S,N,K=Q.shape
  t=np.arange(1,K+1,dtype='i8')
  A=np.zeros((S,K),dtype='i8');B=A
  for i in range(N-1):
   B=np.minimum(B+Q[:,i],A+11*t)
   if i<N-2:
    X=B-A
    A=A+np.minimum(np.minimum(4*t,X),np.minimum((X+t)//2,(X+3*t)//3))
  w=d['tau']*(m.T-2*t)+d['epsilon'];assert (w>0).all()and (np.diff(w)<0).all()
  weights.append(w);limits.append(B)
  reduction=np.cumsum(np.diff(B,axis=1,prepend=0).sum(axis=0)*w)
  costs={k:F(k*L['service_cost'])-F(int(reduction[k-1]),10*S)for k in range(L['min_services'],K+1)}
  options.append(costs)
 return baseline+sum(min(q.values())for q in options),avail,limits,weights,options,baseline
def extra(available,consumed,limit):
 # Maximize each prefix subject to every later queue retaining nonnegative supply.
 room=np.minimum.accumulate((available-consumed.cumsum(axis=1))[:,::-1],axis=1)[:,::-1]
 assert np.all(room>=0)
 want=limit.cumsum(axis=1)
 ext=want+np.minimum.accumulate(np.minimum(0,room-want),axis=1)
 return np.diff(ext,axis=1,prepend=0)
def make(Q,mode,step,price):
 S,N,K=Q.shape
 Y=np.zeros((S,K),dtype='i8')
 solution=np.zeros((S,N,K),dtype='i8')
 target=np.asarray([0,1,1,3,3,3,6,6,6,9,9,9])
 for i in range(N-1):
  if i>=mode or i==N-2:
   supply=(11-Y).cumsum(axis=1)
   board=np.diff(supply+np.minimum.accumulate(np.minimum(0,Q[:,i]-supply),axis=1),axis=1,prepend=0)
  else:
   board=np.empty_like(Y);spent=0
   # First recover the same integer alightings at minimum seat consumption.
   for k in range(K):
    cap=np.minimum(11,Y[:,k]+Q[:,i,k]-spent)
    on=np.maximum(target[cap],Y[:,k])
    board[:,k]=on-Y[:,k];spent=spent+board[:,k]
   # Restore additional passengers without cutting into future target loads.
   if step<3:limit=np.minimum(11-Y-board,step)
   else:limit=np.minimum(11-Y-board,np.where(price[:,i,:]>step-3,1,2))
   board+=extra(Q[:,i,:],board,limit)
  solution[:,i]=board;Y=(Y+board)*13//20
 return solution
def run():
 n,ip,out,sec=sys.argv[1:];root=P(os.environ['OR_ROOT']);end=float(os.environ['OR_UNTIL'])-20
 spec=read(root/'jobs.json')[n];assert n=='P0412-large'and sha(ip)==spec['sha'][0]
 d=read(ip);m=Timetable(d)
 lo,Q,limits,w,costs,base=derive(d,m)
 old=root/'runs'/os.environ.get('OR_PREVIOUS_KEY',n+'_2')
 warm=read(old/'candidate.json')
 assert check(d,warm,m)['passed']
 p=warm['decision_values']
 assert all(len(t)==250 for t in p['departure_indices'])
 prices=np.load(old/'queue-prices.npy',allow_pickle=False).reshape((2,)+Q[0].shape)
 prices=prices[:,:,:,::-1].cumsum(axis=3)[:,:,:,::-1]
 best=np.asarray(p['boarding'],dtype='i8')
 wins=[]
 def better(line,new):
  # Full-length decisions remain feasible upon deleting any suffix of trains.
  x=np.cumsum(new.sum(axis=1),axis=1)
  assert np.all(x<=limits[line])
  old=best[:,line]
  choose=(new.sum(axis=1)@w[line])>(old.sum(axis=1)@w[line])
  old[choose]=new[choose]
  return int(choose.sum())
 for mode,step in [(10,2),(12,1),(32,2),(8,3),(6,5),(16,7),(4,2),(64,2),(96,3),(133,2),(133,16)]:
  if time.monotonic()>end-20:break
  wins.append((mode,step,sum(better(i,make(Q[i],mode,step,prices[i]))for i in range(2))))
 plans=[];selected=[];obj=base
 for i,L in enumerate(d['lines']):
  reduction=np.cumsum(best[:,i].sum(axis=(0,1))*w[i])
  choices={k:F(k*L['service_cost'])-F(int(reduction[k-1]),10*m.S)for k in costs[i]}
  count=min(choices,key=choices.get);plans.append(list(range(2,2*count+1,2)));obj+=choices[count]
  selected.append(best[:,i,:,:count])
 board=[[line[z].tolist()for line in selected] for z in range(m.S)]
 cand=dict(objective_value=float(obj),decision_values=dict(encoding='scenario_train_boardings_v1',departure_indices=plans,boarding=board))
 validation=check(d,cand,m)
 assert validation['passed'] and abs(validation['objective_recomputed']-float(obj))<1.e-7 and lo<=obj
 store('candidate.json',cand)
 np.savez('prefix_caps.npz',bound=np.array(limits))
 store('certificate.json',dict(proof=proof,base=str(base),prefix_sha256=sha('prefix_caps.npz'),count_costs=[{str(k):str(v)for k,v in cc.items()}for cc in costs],validation=validation,wins=wins))
 store(out,dict(lower_bound=str(lo),upper_bound=str(obj),exact_equality=lo==obj,instance_sha256=spec['sha'][0],method='Integer envelope on every service prefix, boarding recovery preserving future queues'))
 print('new bounds',float(lo),float(obj),'width percent',float(100*(obj-lo)/obj),flush=True)
if __name__=='__main__':run()


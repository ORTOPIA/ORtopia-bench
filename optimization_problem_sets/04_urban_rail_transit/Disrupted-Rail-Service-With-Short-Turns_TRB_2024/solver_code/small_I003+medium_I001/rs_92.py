import sys,time,itertools
import solver as s
class Rules:
 def __init__(self,seq):self.seq=seq;self.idx=[0,0]
 def __getitem__(self,r):
  j=self.idx[r];self.idx[r]+=1
  return self.seq[r][min(j,len(self.seq[r])-1)]
def find(d):
 t0=time.time();best=None
 z=d['completed_model_data']
 basejobs=s.baseline(d);be=s.evaluate(d,basejobs,normal=True);be['jobs']=basejobs
 H=d['operational_parameters']['admissible_headways_s'][2:]
 result=[];seen=set()
 def assess(approach):
  nonlocal best
  pol=Rules(approach)
  jobs=s.plan(d,pol)
  if not jobs:return
  hh=tuple(tuple(j['headway'] for j in jobs if j['phase']=='loop'and j['agent']==x)for x in (0,1))
  if hh in seen:return
  seen.add(hh)
  rec=s.recovery_cut(d,jobs,be)
  if rec is None:return
  jobs,res=rec;score=res['reward']
  if result and score<=result[-1][0]:return
  v=s.check_complete(d,jobs,res,s.baseline,s.evaluate,s.validate)
  if not v['passed']:return
  result.append((score,hh));best=dict(objective_value=score,objective_bound=None,solution=dict(jobs=jobs,**res))
 for a,b in itertools.product(H,repeat=2):
  assess([[a],[b]])
  if time.time()-t0>65:break
 if not result:return
 for _ in range(3):
  before=result[-1][0]
  for side in (0,1):
   for j in range(len(result[-1][1][side])-1,-1,-1):
    for a in H:
     move=[list(v)+[500]for v in result[-1][1]]
     if j>=len(move[side]):continue
     move[side][j]=a;assess(move)
     if time.time()-t0>115:break
    if time.time()-t0>115:break
  if before==result[-1][0] or time.time()-t0>115:break
 return best

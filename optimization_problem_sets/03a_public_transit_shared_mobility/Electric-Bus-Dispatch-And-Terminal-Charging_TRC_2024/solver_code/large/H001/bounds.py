import numpy as np

def solve(d, a):
  # q services require q distinct batteries. Ignoring arrival restrictions and departures,
  # select optimal battery-service pairs by minimum charge slots needed.
  E=np.repeat(a['service_soc'],a['target_service'])
  need=np.maximum(0,np.ceil((E[:,None]-a['battery'][None,:]-1e-7)/9))
  M=10**5
  c=np.c_[need,np.zeros((len(E),len(E)))]
  slots=10*d['chargers'];b=d['buses']
  assert d['charge_slots']==12 and min(a['arrival'])>0 and d['soc_per_slot']==9
  # independently prove max q using dual of resource-constrained assignment.
  # bucket batteries by rank, solve LP dual service value - price*need
  import gurobipy as gp
  env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
  m=gp.Model(env=env);m.Params.Threads=1
  z=m.addMVar(d['routes']);w=m.addMVar(b);rho=m.addMVar(1)
  r=np.maximum(0,np.ceil((a['service_soc'][:,None]-a['battery'][None,:]-1e-7)/9))
  for j,row in enumerate(r):m.addConstr(w+z[j]+rho*row>=1)
  m.setObjective(z@a['target_service']+w.sum()+slots*rho);m.optimize()
  assert m.Status==2
  price=max(0,round(float(rho.X[0])*10**6));h=np.maximum(0,np.rint(z.X*1e6)).astype('i8')
  u=np.maximum(0,(10**6-r.astype('i8')*price-h[:,None]).max(axis=0))
  q=int((h@a['target_service']+u.sum()+slots*price)//10**6)
  val=d['cost_service']*(len(E)-q)+d['cost_deadhead']*max(0,int(a['target_deadhead'].sum())+q-b)-d['reward_charge']*slots*9
  return val

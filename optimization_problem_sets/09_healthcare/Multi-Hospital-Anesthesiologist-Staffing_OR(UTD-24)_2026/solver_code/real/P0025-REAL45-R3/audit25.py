def audit_policy(x,D,dec):
 n=len(x["people"]);k=len(x["center"])
 r=dec['regular'];b=dec['reserve'];ids=dec['calls']['columns'];Q=dec['calls']['rows']
 assert len(r)==len(b)==101 and len(Q)==len(D) and ids==[i for i,a in enumerate(b)if a]
 assert all(t in (0,1)for t in b)
 for i,loc in enumerate(r):
  assert loc==-1 or (not b[i] and loc in x['people'][i]['regular_sites'])
 for i,j in x['priority_pairs']:assert b[i]>=b[j]
 m=sum(b);reg=[r.count(i)for i in range(k)]
 costs=[];call_count=0
 for demand_row,row in zip(D.tolist(),Q):
  assert len(row)==m
  deploy=dict(zip(ids,row))
  assert all(t==-1 or (0<=t<k and t in x['people'][i]['regular_sites'])for i,t in deploy.items())
  for i,j in x['priority_pairs']:
   if deploy.get(j,-1)>=0:assert deploy.get(i,-1)==deploy[j]
  u=m-row.count(-1);cost=30000*m+20000*u;call_count+=u
  for i,t in enumerate(demand_row):
   delta=(t-x['center'][i])*800
   low=x['lower_at_center'][i]+delta;high=x['upper_at_center'][i]+delta
   assert high>=low>=0
   staff_hours=800*(reg[i]+row.count(i))
   cost+=max((high-staff_hours)*375,(staff_hours-low)*250)
  costs.append(cost)
 worst=max(costs)
 return dict(worst_cents=worst,regular_by_site=reg,reserve_count=m,regular_count=sum(reg),unassigned=n-m-sum(reg),demand_rows=len(Q),deployed_calls=call_count,ineligible_calls=0,worst_demand_rows=costs.count(worst),worst_example=D[costs.index(worst)].tolist())

C=x['customers'];H=x['horizon'];M=x['M'];Q=x['truck_capacity'];W=x['truck_time'];F0=x['drone_time'];E=x['endurance'];c=x['truck_cost'];d=x['drone_cost']
I=[0]+C;j0=x['destination'];J=C+[j0];nodes=I+[j0]
wt,dl,alpha,beta=({int(i):v for i,v in x[t].items()} for t in ['demand','deadline','alpha','beta'])
R=x['drone_eligible']
def check(tour,flights):
 assert tour[0]==0 and tour[-1]==j0 and len(set(tour))==len(tour)
 tim={0:0};fl={};cost=0;last=0;wait={}
 end=0
 for i,j,k in sorted(flights,key=lambda a:tour.index(a[0])):
  assert j in R and j not in tour and j not in fl
  assert tour.index(i)>=end and tour.index(k)>tour.index(i) and F0[i][j]+F0[j][k]<=E
  fl[j]=(i,k);end=tour.index(k)
 for i,k in zip(tour,tour[1:]):
  arr=tim[i]+W[i][k];cost+=c*W[i][k];t=arr
  for j,(f,l) in fl.items():
   if l==k:
    tim[j]=tim[f]+F0[f][j];t=max(t,tim[j]+F0[j][l]);cost+=d*(F0[f][j]+F0[j][l])
  tim[k]=t;wait[k]=t-arr
 assert tim[j0]<=H
 load=sum(wt[j]for j in C if j in tim)
 assert load<=Q
 cost+=sum(alpha[j]*max(0,tim[j]-dl[j])if j in tim else beta[j]for j in C)
 return cost,dict(route=tour,times=[tim[i] for i in tour],flights=[dict(launch=i,customer=j,recover=k,delivery_time=tim[j])for j,(i,k)in fl.items()],waiting=wait,used=1,load=load,rejected=[j for j in C if j not in tim])
# Greedy segment extension

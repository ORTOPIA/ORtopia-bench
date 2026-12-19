"""P0470 registered large-instance feasibility checks."""

from fractions import Fraction
import numpy as np

def counts(n,m,s,d):
    arc=n*n+n+1
    binary=m*(3*arc+n+1)+s*n*(m+2)
    cont=2*(n+1)*m+s*(m*(4*n+5)+3*n+1)
    r0=m*(5*n+7+(6*n+1)*d)+4*n-d
    r1=m*(4*n*n+11*n+6+(6*n+2)*d)+9*n
    return dict(variables=binary+cont+n*m,constraints=r0+s*r1,first_stage_constraints=r0,constraints_per_scenario=r1,
                binary_variables=binary,continuous_variables=cont,general_integer_variables=n*m)

def truck_time(a,i,j,selection=slice(None)):
    # Three exact travel times at each arc. Speeds are distance/time and differ
    # across scenarios, independently of decisions; the idle depot arc is zero.
    return a['road'][i,j]*(np.array([12,18,26],dtype='i4')[a['speed_class'][selection,i,j-1]])

def feasible_sortie(d,a,seg):
    launch,*flight,landing=seg
    return (len(flight)>0 and set(flight)<=set(map(int,a['eligible'])) and
            int(a['demand'][flight].sum())<=d['drone_capacity'] and
            sum(int(a['air'][i,j]) for i,j in zip(seg,seg[1:]))+int(a['flight_service'][flight].sum())<=d['endurance'])

def evaluate(d,a,policy,selection=slice(None),expand=False):
    n,m=d['customers'],d['pairs'];ns=len(a['speed_class'][selection])
    zero=np.zeros(ns,'i8'); stage={}; rec={};expense=0;expected=0
    done=[];frac=policy['wait_fraction']
    if len(policy['vehicles'])!=m or type(frac)!=int or not 0<=frac<=16:raise ValueError('Invalid policy')
    def put(name,idx,val):stage[name,tuple(idx)]=int(val)
    def emit(name,idx,val):
        if expand:rec[name,tuple(idx)+(0,)]=val
    for k,veh in enumerate(policy['vehicles']):
        truck=[0,*veh['truck'],n+1];sorties=veh['sorties']
        if len(set(truck))!=len(truck):raise ValueError('Repeated truck stop')
        launches={trip[0]:trip for trip in sorties};landings={trip[-1] for trip in sorties}
        if len({node for f in sorties for node in f})!=sum(map(len,sorties)):raise ValueError('Overlapping sorties')
        deliveries=[*truck[1:-1],*[i for trip in sorties for i in trip[1:-1]]];done+=deliveries
        if int(a['demand'][deliveries].sum())>d['truck_capacity']:raise ValueError('Truck overloaded')
        if deliveries:put('u',[k],1);expense+=d['deployment_cost']
        ht={};tau={};phi={0:zero};arr=zero
        for i,j in zip(truck,truck[1:]):
            if i in launches:
                trip=launches[i]
                if trip[-1]!=j or not feasible_sortie(d,a,trip):raise ValueError('Sortie cannot synchronize')
                put('y',[i,j,k],1);payload=int(a['demand'][trip[1:-1]].sum());energy=0;put('w',[i,k],payload)
                t=phi[i]+int(a['service'][i])+d['launch']
                for u,v in zip(trip,trip[1:]):
                    put('hat_y',[u,v,k],1);air=int(a['air'][u,v]);t=t+air;ht[v]=t
                    expense+=d['flight_cost']*air
                    if v==j:break
                    put('z',[v,k],1);payload-=int(a['demand'][v]);put('w',[v,k],payload)
                    service=int(a['flight_service'][v]);energy+=air+service;put('e',[v,k],energy)
                    phi[v]=t;t=t+service;expense+=d['flight_cost']*service
            else:put('x',[i,j,k],1)
            dep=(np.maximum(arr+int(a['service'][i]),ht[i])+d['retrieval'] if i in landings else phi[i]+int(a['service'][i]))
            if i in launches:dep=dep+d['launch']
            travel=truck_time(a,i,j,selection)
            wait=np.maximum(0,int(a['opening'][j])-dep-travel)*frac//16 if j<=n else zero
            emit('omega',[i,k],wait);arr=dep+travel+wait;tau[j]=arr
            if j<=n:phi[j]=arr
            expense+=d['truck_cost']*int(a['road'][i,j])
        for i in deliveries:
            p=phi[i];early=np.maximum(0,int(a['opening'][i])-p);late=np.maximum(0,p-int(a['closing'][i]))
            emit('phi',[i],p);emit('delta_minus',[i],early);emit('delta_plus',[i],late)
            emit('alpha',[i],early>0);emit('beta',[i],late>0)
            expected+=int(early.sum())*d['early_cost']+int(late.sum())*d['late_cost']
        if expand:
            for i in range(1,n+2):
                emit('tau',[i,k],tau.get(i,zero));emit('hat_tau',[i,k],ht.get(i,zero))
                if i<=n:
                    truck_ready=tau.get(i,zero)+int(a['service'][i]);drone=ht.get(i,zero)
                    emit('bar_tau',[i,k],np.maximum(truck_ready,drone));emit('gamma',[i,k],truck_ready>=drone)
        # A drone may fly directly to the terminal, so its own deadline is
        # checked independently of its truck's last arc.
        late=np.maximum(0,np.maximum(arr,ht.get(n+1,zero))-d['depot_end'])
        emit('delta',[k],late);expected+=int(late.sum())*int(a['return_cost'][k])
    if sorted(done)!=list(range(1,n+1)):raise ValueError('Customer service is incomplete')
    return Fraction(expense*ns+expected,ns),stage,rec

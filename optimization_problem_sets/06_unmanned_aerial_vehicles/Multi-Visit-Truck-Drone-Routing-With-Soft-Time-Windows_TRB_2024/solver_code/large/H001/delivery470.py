"""Physical first-stage routing and scenario-dependent recourse for the original delivery SAA."""
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZipFile, ZipInfo

import numpy as np

PARENT = 'e3c5afe63744cf6152694c18a932cec00064fcee1a2951381a24b270eb76bce5'
METHOD = 'scenario_delivery_routes_with_original_matrix_replay'


def generate(rng, small=False):
    n, m, scenarios = (4, 2, 4) if small else (12, 3, 8192)
    points = rng.choice(np.setdiff1d(np.arange(225), [112]), size=n, replace=False)
    coords = np.vstack(([7, 7], np.column_stack(np.divmod(points, 15)), [7, 7])).astype('i2')
    delta = coords[:, None].astype('i4') - coords[None, :]
    road = np.abs(delta).sum(axis=2).astype('i2')
    # Euclidean flight distances at a resolution of 1/16 distance unit, then
    # constant drone speed; all generated coefficients have exact tick values.
    air = np.rint(16 * np.sqrt(np.square(delta).sum(axis=2))).astype('i2')
    demand = np.r_[0, rng.integers(1, 7, n), 0].astype('i2')
    demand[1:3] = (2, 4)
    demand[n] = max(6, demand[n])
    eligible = np.where((demand > 0) & (demand <= 4))[0].astype('i2')
    opening = np.r_[0, rng.integers(28, 340, n), 0].astype('i2')
    window = np.r_[0, rng.integers(20, 92, n), 0].astype('i2')
    service = np.r_[0, rng.integers(8, 24, n), 0].astype('i2')
    flight_service = np.r_[0, rng.integers(5, 16, n), 0].astype('i2')
    speed_class = rng.integers(0, 3, (scenarios, n+1, n+1), dtype='u1')
    # The complete admissible directed graph excludes self loops. Both copies
    # of the depot have the same location and a zero-length direct arc.
    for i in range(1, n+1):speed_class[:, i, i-1] = 0
    speed_class[:, 0, n] = 0
    d = dict(customers=n, pairs=m, scenarios=scenarios, tick=16, truck_capacity=int(np.ceil(demand.sum()/m))+3,
             drone_capacity=4, endurance=210, launch=4, retrieval=5, depot_end=480, big_m=32768,
             truck_cost=5, flight_cost=2, deployment_cost=70, early_cost=1, late_cost=3,
             scope='Full original two-stage sampled truck/drone Eq. (21). Shared first-stage tours, soft-window waiting and synchronization adapt to each sampled arc-time realization.',
             input_convention='Monetary coefficients are per recorded distance/time tick. Euclidean flight distances are rounded once to 1/16, as measured distance inputs. Truck speed is sampled independently by arc and scenario. Payload, energy, time windows and truck capacity are finite.',
             search_scope='The lower bound covers all source routes and dwell decisions. Upper bounds are feasible policies searched over paired truck routes, synchronized sorties and scenario-specific dwell. A positive gap certifies bounds only.')
    return d,dict(coords=coords,road=road,air=air,demand=demand,eligible=eligible,opening=opening,
                  closing=opening+window,service=service,flight_service=flight_service,speed_class=speed_class,
                  return_cost=rng.integers(5,10,m,dtype='i2'))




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


def bounds(d,a):
    # A served customer needs an incoming and an outgoing truck or drone arc.
    # Allocate 0..100% of every arc's cost to its tail and the rest to its head.
    # Any unassigned depot arc contributions and soft-window costs are nonnegative.
    n,m=d['customers'],d['pairs'];eligible=set(map(int,a['eligible']))
    fleet=(int(a['demand'].sum())+d['truck_capacity']-1)//d['truck_capacity']
    costs=[]
    for i in range(1,n+1):
        incoming=[j for j in range(n+1) if j!=i];outgoing=[j for j in range(1,n+2) if j!=i]
        row=[]
        for A,coef in ((a['road'],d['truck_cost']),(a['air'],d['flight_cost'])):
            row.append((coef*int(A[incoming,i].min()),coef*int(A[i,outgoing].min())))
        costs.append(row)
    totals=[]
    for k in range(17):
        total=16*fleet*d['deployment_cost']
        for i,(road,air) in enumerate(costs,1):
            truck=(16-k)*road[0]+k*road[1]
            flight=(16-k)*air[0]+k*air[1]+16*d['flight_cost']*int(a['flight_service'][i])
            total+=min(truck,flight) if i in eligible else truck
        totals.append(total)
    # Truck-only customers also pay inevitable lateness when even their
    # scenario-wise shortest road-only drive (no service, waiting or launches)
    # from the depot arrives after the window. Every used truck arc propagates
    # time by (16a) or (16b), so this relaxation applies to every full solution.
    mandatory=sorted(set(range(1,n+1))-eligible);late_ticks=0
    for start in range(0,d['scenarios'],256):
        sel=slice(start,min(start+256,d['scenarios']))
        D=np.full((sel.stop-start,n+1,n+1),2**28,'i4')
        for i in range(n+1):
            D[:,i,i]=0
            for j in range(1,n+1):
                if i!=j:D[:,i,j]=truck_time(a,i,j,sel)
        for k in range(1,n+1):
            D=np.minimum(D,D[:,:,k,None]+D[:,None,k,:])
        late_ticks+=int(np.maximum(0,D[:,0,mandatory]-a['closing'][mandatory]).sum())
    return Fraction(max(totals),16)+Fraction(late_ticks*d['late_cost'],d['scenarios'])


def initial(d,a,rng):
    n,m=d['customers'],d['pairs']
    orders=[[] for _ in range(m)];loads=[0]*m
    for i in sorted(rng.permutation(np.arange(1,n+1)).tolist(),key=lambda i:-int(a['demand'][i])):
        k=min(range(m),key=lambda k:loads[k])
        orders[k].append(i);loads[k]+=int(a['demand'][i])
    if max(loads)>d['truck_capacity']:return None
    for r in orders:rng.shuffle(r)
    return orders


def make_policy(d,a,orders,rng):
    n=d['customers'];plans=[]
    for order in orders:
        remaining=list(order);flights=[]
        # Candidate movements can assign multiple nonoverlapping sorties to a
        # truck and several eligible customers to a sortie, within both limits.
        if rng.random()<.85:
            for _ in range(len(order)):
                if len(remaining)<2:break
                size=int(rng.integers(1,min(3,len(remaining)-1)+1))
                start=int(rng.integers(0,len(remaining)-size+1))
                full=[0,*remaining,n+1];trip=full[start:start+size+2]
                if any(set(trip)&set(f) for f in flights) or not feasible_sortie(d,a,trip):continue
                flights.append(trip);del remaining[start:start+size]
        plans.append(dict(truck=remaining,sorties=flights))
    return dict(orders=orders,vehicles=plans,wait_fraction=int(rng.integers(0,17)))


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

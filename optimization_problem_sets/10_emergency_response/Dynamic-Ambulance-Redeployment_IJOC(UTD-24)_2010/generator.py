"""P0526: full spatial call process and event-by-event dispatch simulator."""
from bisect import bisect_right
from collections import Counter
import math
import numpy as np


def generate(seed, scale="large"):
    rng=np.random.default_rng(seed)
    n,c,r,b,h={'small':(3,4,3,4,2),'medium':(7,8,5,9,4),'large':(15,13,11,18,6)}[scale]
    c+=int(rng.integers(0,3));r+=int(rng.integers(0,2))
    X,Y=rng.uniform(3.,6.,2)
    def cuts(w,n):
        return np.r_[0.,rng.dirichlet(np.full(n,7.)).cumsum()*w]
    x,y=cuts(X,c),cuts(Y,r)
    cells=[[float(x[i]),float(y[j]),float(x[i+1]),float(y[j+1])] for j in range(r) for i in range(c)]
    def point():return rng.uniform([0,0],[X,Y]).tolist()
    def fixed(status,pos,t):return dict(status=status,origin=pos,destination=pos,start_time=t)
    bases={'B'+str(i+1):point() for i in range(b)}
    hospitals={'H'+str(i+1):point() for i in range(h)}
    starts=[0,5,10,15,20,24]
    areas=np.array([(u-i)*(v-j) for i,j,u,v in cells])
    density=rng.lognormal(0,.7,(len(starts)-1,len(cells)))
    density*=rng.uniform(.55,1.1,(len(density),1))*n/(density@areas)[:,None]
    arrival=dict(region=dict(type='rectangle_union',rectangles=[[0,0,X,Y]]),
       subregions=[dict(type='rectangle_union',rectangles=[z]) for z in cells],
       representatives=[[(i+u)/2,(j+v)/2] for i,j,u,v in cells],
       intensity=dict(type='cell_step',period=24,time_starts=starts,densities=density.tolist(),
                      aggregate_rates=(density@areas).tolist()))
    eta=rng.uniform(.38,.84)
    laws=dict(call_priority=dict(order=['urgent','routine'],urgent=['urgent'],probabilities=dict(urgent=eta,routine=1-eta)),
      transport=dict(type='bernoulli',probability=rng.uniform(.42,.89)),
      hospital_selection=dict(type='categorical',probabilities=dict(zip(hospitals,rng.dirichlet(np.full(h,2.)).tolist()))),
      activity_durations=dict(scene=dict(type='exponential',mean=rng.uniform(.15,.4)),
         hospital=dict(type='exponential',mean=rng.uniform(.25,.65)),
         turnout=dict(type='deterministic',value=rng.uniform(.009,.02),en_route=0.)))
    t=rng.uniform(.7,3.)
    capacity=2*n+int(rng.integers(0,n))
    A=[fixed('idle_at_base',bases['B'+str(1+int(i))],0.) for i in rng.integers(0,b,n)]
    C=[None]*capacity
    i=int(rng.integers(n))
    mode=int(seed%4)
    if mode==0:
        C[0]=dict(status='queued',arrival_time=t,location=point(),priority='urgent' if rng.random()<eta else 'routine')
        evt=dict(type='call_arrival',call_slot=1)
    elif mode==1:
        A[i]=fixed('transferring_at_hospital',hospitals[rng.choice(list(hospitals))],t-rng.uniform(.1,.47))
        evt=dict(type='finishes_at_hospital',ambulance=i+1)
    elif mode==2:
        A[i]=fixed('transferring_at_hospital',hospitals[rng.choice(list(hospitals))],t)
        evt=dict(type='arrives_at_hospital',ambulance=i+1)
    else:
        A[i]=fixed('idle_at_base',A[i]['origin'],t)
        evt=dict(type='arrives_at_base',ambulance=i+1)
    for j in range(n):
        if j!=i and rng.random()<.32:
            A[j]=fixed('serving_at_scene',point(),t-rng.uniform(.01,.15))
    initial=dict(tau=t,ambulances=A,calls=C,event=evt)
    p=dict(arrival=arrival,bases=bases,hospitals=hospitals,laws=laws,initial_state=initial,
          discount_factor=rng.uniform(.82,.991),response_threshold=8/60,horizon=336,
          subregion_count=len(cells),fleet_size=n,queue_capacity=capacity,
          loss=dict(rate_scale=rng.uniform(.12,1.8),service_rates=[dict(type='constant',rate=rng.uniform(1.1,2.)) for _ in cells]),
          travel=dict(feature_time=dict(type='euclidean_constant_speed',speed=rng.uniform(8.,14.))),
          api=dict(action_replications=12,basis_count=6,fit_iterations=2,holdout_replications=96,
                   initial_coefficients=[0.]*6,policy_replications=30))
    return dict(id=f'{scale}_{seed}',parameters=p,
         model='One event per transition. Policy sees the observed state only upon completion at hospital. No transport returns by default to the nearest base. Empty call slots are reusable. Full queue arrivals are diverted. Periodic cell intensities independent of service clocks.'),{}


def generate_oracle(rng,d,a):
    return dict(entropy=rng.integers(0,2**32,size=8,dtype=np.uint32))


def _next_call(intensity,t,g):
    """Exact piecewise-constant hazard inversion across midnight."""
    residual=g.exponential()
    while True:
        day=math.floor(t/24)
        j=bisect_right(intensity['time_starts'],t-24*day)-1
        end=24*day+intensity['time_starts'][j+1]
        rate=intensity['aggregate_rates'][j]
        if residual<rate*(end-t):return t+residual/rate,j
        residual-=rate*(end-t)
        t=end


def replay(d,entropy,replicate,choose):
    """Run one natural path. choose(t, done, statuses, calls) returns a base name.
    Status records contain observed start, origin and destination, no completion
    times of stochastic phases. Common arrival streams can be replayed under any policy.
    """
    from copy import deepcopy
    p=d['parameters'];state=deepcopy(p['initial_state']);t=state['tau']
    A=state['ambulances'];C=state['calls'];B=p['bases'];H=p['hospitals']
    speed=p['travel']['feature_time']['speed']
    law=p['laws'];activity=law['activity_durations']
    distance=lambda x,y:math.dist(x,y)/speed
    seeds=np.random.SeedSequence(list(map(int,entropy)),spawn_key=(int(replicate),)).spawn(4)
    clock,marks,service,routing=[np.random.default_rng(k) for k in seeds]
    areas=p['arrival']['subregions']
    cells=[z['rectangles'][0] for z in areas]
    size=np.array([(u-x)*(v-y) for x,y,u,v in cells])
    intensity=p['arrival']['intensity']
    mass=np.asarray(intensity['densities'])*size
    mass/=mass.sum(1,keepdims=True)
    due=np.full(len(A),np.inf);events=Counter();visits=Counter()
    turnout=activity['turnout']['value']
    penalty=0.;late=diverted=0
    def position(q):
        if q['status']!='returning_to_base':return q['origin']
        length=distance(q['origin'],q['destination'])
        f=min(1.,(t-q['start_time'])/length) if length>0 else 1.
        return [(1-f)*u+f*v for u,v in zip(q['origin'],q['destination'])]
    def change(i,status,x,y,dt,**kw):
        A[i]=dict(status=status,origin=x,destination=y,start_time=t,**kw)
        due[i]=t+dt
    def return_to(i,b):
        x=A[i]['destination']
        if b not in B:raise ValueError('invalid base')
        change(i,'returning_to_base',x,B[b],distance(x,B[b]))
    def redeploy(i):
        actions=choose(t,i,deepcopy(A),deepcopy(C))
        visits[actions]+=1
        return_to(i,actions)
    def assign():
        jobs=sorted((law['call_priority']['order'].index(q['priority']),q['arrival_time'],j)
                    for j,q in enumerate(C) if q and q['status']=='queued')
        for _,_,j in jobs:
            free=[i for i,q in enumerate(A) if q['status'] in ('idle_at_base','returning_to_base')]
            if not free:return
            y=C[j]['location']
            i=min(free,key=lambda u:distance(position(A[u]),y))
            x=position(A[i])
            C[j].update(status='assigned',ambulance=i+1)
            lag=turnout if A[i]['status']=='idle_at_base' else 0.
            if lag:change(i,'turnout',x,x,lag,call_slot=j+1)
            else:
                change(i,'going_to_scene',x,y,distance(x,y),call_slot=j+1)
                events['departs_for_scene']+=1
    first=state['event']
    events[first['type']]+=1
    if first['type']=='finishes_at_hospital':redeploy(first['ambulance']-1)
    for i,q in enumerate(A):
        if q['status'] in ('serving_at_scene','transferring_at_hospital'):
            kind='scene' if q['status']=='serving_at_scene' else 'hospital'
            due[i]=t+service.exponential(activity[kind]['mean'])
    assign()
    arrival,block=_next_call(intensity,t,clock)
    while t<=p['horizon']:
        start=t
        i=int(np.argmin(due));q=A[i]
        if arrival<due[i]:
            t=arrival
            k=int(marks.choice(len(cells),p=mass[block]))
            x,y,u,v=cells[k]
            loc=marks.uniform([x,y],[u,v]).tolist()
            priority='urgent' if marks.random()<law['call_priority']['probabilities']['urgent'] else 'routine'
            if None in C:C[C.index(None)]=dict(status='queued',location=loc,priority=priority,arrival_time=t)
            else:diverted+=1
            events['call_arrival']+=1
            arrival,block=_next_call(intensity,t,clock)
        else:
            t=float(due[i])
            s=q['status'];x=q['destination']
            if s=='turnout':
                j=q['call_slot']-1;y=C[j]['location']
                change(i,'going_to_scene',x,y,distance(x,y),call_slot=j+1)
                events['departs_for_scene']+=1
            elif s=='going_to_scene':
                j=q['call_slot']-1;c=C[j]
                assert c['ambulance']==i+1 and c['location']==x
                if c['priority']=='urgent' and t-c['arrival_time']>p['response_threshold']:
                    penalty+=p['discount_factor']**start
                    late+=1
                C[j]=None
                change(i,'serving_at_scene',x,x,service.exponential(activity['scene']['mean']))
                events['arrives_at_scene']+=1
            elif s=='serving_at_scene':
                if routing.random()<law['transport']['probability']:
                    probs=law['hospital_selection']['probabilities']
                    y=H[routing.choice(list(H),p=list(probs.values()))]
                    change(i,'going_to_hospital',x,y,distance(x,y))
                    events['leaves_for_hospital']+=1
                else:
                    return_to(i,min(B,key=lambda b:distance(x,B[b])))
                    events['no_transport']+=1
            elif s=='going_to_hospital':
                change(i,'transferring_at_hospital',x,x,service.exponential(activity['hospital']['mean']))
                events['arrives_at_hospital']+=1
            elif s=='transferring_at_hospital':
                if t<=p['horizon']:redeploy(i)
                events['finishes_at_hospital']+=1
            elif s=='returning_to_base':
                change(i,'idle_at_base',x,x,np.inf)
                events['arrives_at_base']+=1
            else:raise ValueError(s)
        if t<=p['horizon']:assign()
    return dict(events=dict(events),bases=dict(visits),diverted=diverted,late=late,discounted_cost=penalty,
                pending=sum(c is not None for c in C),finish=t)


PROBLEM = "P0526"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    if "--case" in sys.argv or "--all" in sys.argv:
        # Published finite cases use their registered construction and seed inputs.
        sys.path.insert(0, str(Path(__file__).resolve().parent / "solver_code"))
        import runtime
        runtime.main("generate")
        raise SystemExit(0)
    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])

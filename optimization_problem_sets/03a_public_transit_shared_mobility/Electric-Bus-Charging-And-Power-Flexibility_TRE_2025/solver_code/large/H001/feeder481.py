"""Shared bus charging, optimal registered demand response, and sampled branch-flow cones."""
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZipFile,ZipInfo
import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import maximum_bipartite_matching

U=256
Z=8192
V=U*Z*Z
PARENT='cbc5982d0c78319caffee64b9eb595ec46ff2d28ae2cf00897ce4ade912238ab'
METHOD='bus_charging_original_follower_and_feeder_bounds'


def generate(rng,small=False):
    b,t,w,buses=(3,16,4,2) if small else (10,24,1536,7)
    wave=np.array([1,6,10]) if small else np.array([2,8,15])
    start=np.repeat(wave,buses)+rng.integers(0,2 if small else 4,3*buses)
    duration=rng.integers(1,3,len(start));dead=rng.integers(0,2 if small else 3,len(start))
    end=start+duration;station=rng.choice(np.arange(1,b),len(start),replace=True)
    supplier=np.arange(b)%min(b,3);rng.shuffle(supplier)
    base=rng.integers(1,3,(b,t))*8
    base+=8*(rng.random((b,t))<.12)
    prices=rng.integers(19,29,t)
    for k in (0,t//3,2*t//3,t-2):prices[k]=rng.integers(3,8)
    market=prices[None,:]+rng.integers(0,9,(w,t))
    pv_ratio=rng.integers(1,5,(w,b))
    sunlight=np.maximum(0,np.rint(4*np.sin(2*np.pi*(np.arange(t)-t/4)/t))).astype(int)
    solar=(pv_ratio[:,:,None]*sunlight+np.where(sunlight,rng.integers(0,3,(w,b,t)),0))
    d=dict(nodes=b,periods=t,scenarios=w,aggregators=int(supplier.max()+1),source_voltage=1,voltage_min_ticks=237,
           voltage_max_ticks=256,reactive_compensation_domain='Source (28) uses a scenario-common capacitor choice. The search exhibits admissible nonnegative injections; the economic lower and stress certificate also hold with unrestricted reactive choices.',
           domain='Paper Eq. (61) first minimizes the fleet on the timetable; fixed optimum chains then enter positive-payment (41), original follower (33),(35)-(40), lossy (25)-(30), time-profiled PV (32), and hard squared-voltage bounds. Physical periodic depot windows and shared nameplates are the registered physical variant in the archived formulation. No thermal ampacity has been added.',
           search_scope='Rational feasible incumbent policies use continuous-bus charging in real scheduling windows, scenario-specific aggregator offers, exact lower-level responses and a scenario-common capacitor schedule. Current ticks are candidate witnesses only; the global bound covers unrestricted continuous source decisions.',
           energy_convention='Power, squared current and injection units are 1/256. Branch impedance units are 1/8192. Trip energy uses 1/(256*T), respecting equations (20) and (21). Economic amounts combine price times power per the source (41).',
           full_battery=128,minimum_battery=16,unit_bus_cost=85,per_charger_capacity=46,
           unserved_compensation=55,depot_node=b-1)
    data=dict(start=start,end=end,duration=duration,dead=dead,station=station,spent=rng.integers(12,24,len(start)),
              price=market,pv=solar,base=base,reactive=rng.integers(1,5,(b,t)),supplier=supplier,
              compensation=rng.integers(7,19,(b,t)),r=rng.integers(43,81,b),x=rng.integers(1,4,b),
              site_cap=rng.integers(92,141,b),price_profile=prices)
    return d,{k:np.array(v,dtype='<i2') for k,v in data.items()}




def schedule(d,a):
    # The original timetable uses end_i + service duration_i + deadhead_i in
    # (9), even though the charging opportunity begins at end_i + deadhead_i.
    ready=a['end']+a['duration']+a['dead']
    compatible=ready[:,None]<=a['start'][None,:];n=len(ready)
    nxt=maximum_bipartite_matching(sparse.csr_matrix(compatible),perm_type='column')
    prev={int(v):i for i,v in enumerate(nxt) if v>=0}
    L={i for i,v in enumerate(nxt) if v<0};R=set();q=list(L)
    while q:
        i=q.pop()
        for j in np.flatnonzero(compatible[i]):
            j=int(j)
            if j==nxt[i] or j in R:continue
            R.add(j)
            if j in prev and prev[j] not in L:L.add(prev[j]);q.append(prev[j])
    cover_left=set(range(n))-L
    if (len(cover_left)+len(R)!=len(prev) or any(i not in cover_left and j not in R for i,j in zip(*np.nonzero(compatible)))):
        raise ValueError('Minimum fleet vertex-cover proof failed')
    chains=[];opps=[]
    for i in sorted(set(range(n))-set(prev)):
        chain=[i]
        while nxt[chain[-1]]>=0:chain.append(int(nxt[chain[-1]]))
        chains.append(chain);row=[]
        for k,trip in enumerate(chain):
            latest=int(a['start'][chain[(k+1)%len(chain)]]-a['dead'][chain[(k+1)%len(chain)]])
            earliest=int(a['end'][trip]+a['dead'][trip])
            if k==len(chain)-1:latest+=d['periods'];site=d['depot_node']
            else:site=int(a['station'][trip])
            ts=sorted({v%d['periods'] for v in range(earliest,latest+1)})
            row.append((trip,site,ts))
        opps.append(row)
    if sorted(i for ch in chains for i in ch)!=list(range(n)):raise ValueError('Trip cover invalid')
    return dict(chains=chains,min_fleet=n-len(prev),left_cover=sorted(cover_left),right_cover=sorted(R),
                compatibility_edges=int(compatible.sum())),opps


def charge(d,a,opps,rng,*,flat=False,cheap=False):
    b,t=d['nodes'],d['periods'];arr=np.zeros((b,t),'i4');policy=[[[] for e in row] for row in opps]
    prices=a['price'].mean(axis=0);order=rng.permutation(len(opps))
    smooth=1000. if flat else (0. if cheap else rng.uniform(.04,1.5))
    jitter=0 if cheap else rng.uniform(.1,9);weights=rng.normal(0,jitter,(b,t))
    for v in order:
        debt=0
        for k,(i,site,ts) in enumerate(opps[v]):
            debt+=int(a['spent'][i])
            if debt>d['full_battery']-d['minimum_battery']:return None
            need=debt
            if not (flat or cheap) and k+1<len(opps[v]):
                need-=int(rng.integers(0,min(debt,max(1,debt//2))+1))
            assigned={}
            for _ in range(need):
                available=[h for h in ts if assigned.get(h,0)<d['per_charger_capacity'] and arr[site,h]<a['site_cap'][site]]
                if not available:return None
                h=min(available,key=lambda h:prices[h]+weights[site,h]+smooth*(arr[site,h]+arr[:,h].sum()/3))
                assigned[h]=assigned.get(h,0)+1;arr[site,h]+=1
            debt-=need
            policy[v][k]=sorted([int(h),int(p)] for h,p in assigned.items())
        if debt:return None
    return policy


def check_charging(d,a,opps,policy):
    arr=np.zeros((d['nodes'],d['periods']),'i8')
    if len(opps)!=len(policy):raise ValueError('Wrong fleet')
    for row,alloc in zip(opps,policy):
        if len(row)!=len(alloc):raise ValueError('Missing charge event')
        debt=0
        for (trip,site,ts),choices in zip(row,alloc):
            debt+=int(a['spent'][trip])
            if debt>d['full_battery']-d['minimum_battery']:raise ValueError('Insufficient bus battery')
            if len(choices)!=len({h for h,p in choices}):raise ValueError('Duplicate charging slot')
            for h,p in choices:
                if h not in ts or type(p)!=int or not 0<=p<=d['per_charger_capacity']:raise ValueError('Charger/window violation')
                debt-=p;arr[site,h]+=p
            if debt<0:raise ValueError('Battery overcharged')
        if debt:raise ValueError('Bus does not depart next day fully charged')
    if np.any(arr>a['site_cap'][:,None]):raise ValueError('Shared station nameplate violation')
    return arr


def allocate(cap,score,total,positive_only=False):
    # Prices are integer, so a per-row threshold also yields an exact dual bound.
    order=np.argsort(-score,axis=-1,kind='stable')
    ranked=np.take_along_axis(np.broadcast_to(cap,score.shape),order,axis=-1)
    if positive_only:ranked=ranked*(np.take_along_axis(score,order,axis=-1)>0)
    use=np.minimum(ranked,np.maximum(0,total[...,None]-np.cumsum(ranked,axis=-1)+ranked))
    out=np.empty_like(use);np.put_along_axis(out,order,use,axis=-1)
    return out


def follower(d,a,policy,selection=slice(None)):
    price=a['price'][selection].astype('i8')
    g=a['supplier']; offer=np.maximum(0,(price[:,None,:]*policy['price_weight']//8)+np.array(policy['offer_bias'])[None,:,:])
    scores=offer[:,g,:]-a['compensation'][None,:,:]
    cap=a['base'][None,:,:].astype('i8')//2;day=a['base'].sum(axis=1,dtype='i8')//4
    cut=allocate(cap,scores,day[None,:],True);total=cut.sum(axis=-1)
    shift_score=-price[:,None,:]-np.array(policy['shift_bias'])[None,:,:]
    target=allocate(cap,shift_score,total)
    up=np.maximum(0,target-cut);down=np.maximum(0,cut-target)
    moved=(up.sum(axis=-1)*int(policy['shift_fraction']))//16
    shift=cut+allocate(up,shift_score,moved)-allocate(down,-shift_score,moved)
    if np.any(shift.sum(axis=-1)!=total) or np.any(cut>cap) or np.any(shift>cap):raise ValueError('Illegal response')
    # Exact continuous knapsack dual: theta is the largest nonnegative
    # unused marginal value, zero if the energy budget has slack.
    theta=np.maximum(0,np.max(np.where(cut<cap,scores,0),axis=-1))
    primal=np.sum(scores*cut,axis=-1)
    dual=theta*day+np.sum(cap*np.maximum(0,scores-theta[:,:,None]),axis=-1)
    if not np.array_equal(primal,dual):raise ValueError('One follower is not globally optimal')
    # LS=LC in daily total, hence NS=0. Any other response pays a nonnegative
    # NS term in (33), and cannot improve the dual-certified cut value.
    return cut,shift,offer[:,g,:],int(np.count_nonzero(cut)),int(np.count_nonzero(shift!=cut))


def network(d,a,p,q):
    # All branch flows and voltages remain exact integers in their own
    # dyadic units. Only return a trajectory after checking each cone and row.
    b=d['nodes'];r=a['r'].astype('i8')[None,:,None];x=a['x'].astype('i8')[None,:,None]
    shape=p.shape;current=np.zeros(shape,'i8');floor=d['voltage_min_ticks']*(V//U);ceil=d['voltage_max_ticks']*(V//U)
    for k in range(30):
        P=np.flip(np.cumsum(np.flip(p*Z+r*current,axis=1),axis=1),axis=1)
        Q=np.flip(np.cumsum(np.flip(q*Z+x*current,axis=1),axis=1),axis=1)
        drop=2*(r*P+x*Q)+(r*r+x*x)*current
        receiving=V-np.cumsum(drop,axis=1)
        if int(receiving.min())<floor or int(receiving.max())>ceil:return None
        sending=np.concatenate((np.full((shape[0],1,shape[2]),V,'i8'),receiving[:,:-1]),axis=1)
        needed=-np.floor_divide(-(P*P+Q*Q),sending)
        if np.all(current>=needed):
            tail=np.zeros((shape[0],1,shape[2]),dtype='i8')
            if (np.any(P-np.concatenate((P[:,1:],tail),axis=1)!=p*Z+r*current)
                or np.any(Q-np.concatenate((Q[:,1:],tail),axis=1)!=q*Z+x*current)
                or np.any(sending-receiving!=drop) or np.any(sending*current<P*P+Q*Q)):
                raise ValueError('Original feeder balance, voltage or cone fails')
            return int(receiving.min()),int(receiving.max()),int(current.max()),int(np.count_nonzero(current)),k+1
        current=np.maximum(current,needed)
    return None


def evaluate(d,a,opps,policy,selection=slice(None)):
    for key,maxval in [('price_weight',32),('shift_fraction',16),('pv_percent',100)]:
        if type(policy[key])!=int or not 0<=policy[key]<=maxval:raise ValueError('Invalid numerical policy')
    for key,rows in [('offer_bias',d['aggregators']),('shift_bias',d['nodes']),('capacitor',d['nodes'])]:
        x=np.asarray(policy[key])
        if x.shape!=(rows,d['periods']) or x.dtype.kind not in 'iu' or np.any(x>256) or np.any(x<(-256 if key!='capacitor' else 0)):
            raise ValueError('Invalid matrix of policy parameters')
    if type(policy['solar_export_allowance'])!=int or not -1<=policy['solar_export_allowance']<=256:raise ValueError('Invalid PV rule')
    bus=check_charging(d,a,opps,policy['charging'])
    cut,shift,offer,ncut,moved=follower(d,a,policy,selection)
    pv=a['pv'][selection].astype('i8')*int(policy['pv_percent'])//100
    if not 0<=policy['pv_percent']<=100:raise ValueError('PV availability is violated')
    net_before_solar=a['base']+bus+shift-cut
    if policy['solar_export_allowance']>=0:
        pv=np.minimum(pv,np.maximum(0,net_before_solar+int(policy['solar_export_allowance'])))
    capacitor=np.asarray(policy['capacitor'],'i8')
    if capacitor.shape!=a['reactive'].shape or np.any(capacitor<0):raise ValueError('Invalid common capacitor policy')
    p=net_before_solar-pv;q=np.broadcast_to(a['reactive']-capacitor,p.shape)
    cert=network(d,a,p,q)
    if cert is None:return None
    total=int(np.sum(a['price'][selection,None,:]*p+offer*cut))
    return Fraction(total,len(p)*U),cert,ncut,moved


def lower_bound(d,a):
    # For any offers, optimal follower cost cannot exceed its zero response.
    # Summing (33) therefore implies payment >= sum(compensation * curtailment).
    # Drop the network and relax all sites; total common bus energy is at
    # least total trip expenditure, with each power unit bought at >= min E[price].
    price=a['price'].astype('i8');W=d['scenarios'];base=a['base'].astype('i8')
    val=int(np.sum(price[:,None,:]*(base-a['pv'])))
    scores=price[:,None,:]-a['compensation'][None,:,:]
    cut=allocate(base[None,:,:]//2,scores,(base.sum(axis=1)//4)[None,:],True)
    val-=int(np.sum(cut*scores))
    val+=int(price.sum(axis=0).min())*int(a['spent'].sum())
    return Fraction(val,W*U)


def stress(d,a,opps,charging,policy):
    # From (25) P_j >= sum downstream p. From the cone, I >= Q^2/Vmax.
    # Completing the square bounds 2*x*Q+(r^2+x^2)*I from below for every
    # possible reactive schedule, even allowing unlimited compensation.
    bus=check_charging(d,a,opps,charging);cut,shift,_,_,_=follower(d,a,policy)
    p=a['base']+bus+shift-cut-a['pv']
    downstream=np.flip(np.cumsum(np.flip(p,axis=1),axis=1),axis=1)
    raw=np.sum(2*a['r'][None,:,None]*downstream,axis=1)
    w,t=map(int,np.unravel_index(np.argmax(raw),raw.shape))
    correction=sum((Fraction(int(x)**2*d['voltage_max_ticks'],U*(int(r)**2+int(x)**2)) for r,x in zip(a['r'],a['x'])),Fraction())
    voltage_upper=1-Fraction(int(raw[w,t]),Z*U)+correction
    return dict(scenario=w,period=t,receiving_voltage_squared_upper=str(voltage_upper),voltage_floor=str(Fraction(d['voltage_min_ticks'],U)),
                proven_infeasible_with_unrestricted_capacitors=voltage_upper<Fraction(d['voltage_min_ticks'],U))


def policy_params(d,a,rng,base=False):
    g=d['aggregators'];b=d['nodes'];t=d['periods']
    return dict(price_weight=0 if base else int(rng.integers(0,10)),
                offer_bias=(np.zeros((g,t),'i4') if base else rng.integers(-9,15,(g,t))).tolist(),
                shift_bias=(np.zeros((b,t),'i4') if base else rng.integers(-10,12,(b,t))).tolist(),
                shift_fraction=0 if base else int(rng.choice([1,2,3,4,6,8,12,16])),
                pv_percent=100 if base else int(rng.choice([82,90,96,100,100,100])),
                solar_export_allowance=0 if base else int(rng.choice([-1,0,0,0,0,1,2,3,5])),
                capacitor=(a['reactive'] if base else rng.integers(0,7,(b,t))).tolist())


def dimensions(d):
    cells=d['nodes']*d['periods']*d['scenarios']
    # Conservative lower count: only P, Q, I and receiving V, and the 4
    # independent physical branch relations. Economic/charging/DR blocks add
    # real variables and rows, but are unnecessary to qualify for admission.
    return dict(variables=4*cells,constraints=4*cells,branch_scenario_times=cells,
                variable_scope='Four branch variables P,Q,I,receiving squared voltage for each branch/scenario/time.',
                constraint_scope='Two loss-adjusted power balances (25)-(26), printed voltage propagation (29), and SOC inequality (30). Additional charging and economic columns/rows excluded.')

"""P0481 registered large-instance feasibility checks."""

from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import maximum_bipartite_matching

U=256

Z=8192

V=U*Z*Z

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

def network(d,a,p,q,current=None):
    # All branch flows and voltages remain exact integers in their own
    # dyadic units. Only return a trajectory after checking each cone and row.
    b=d['nodes'];r=a['r'].astype('i8')[None,:,None];x=a['x'].astype('i8')[None,:,None]
    fixed = current is not None
    shape = p.shape
    if not fixed:
        current = np.zeros(shape, 'i8')
    floor=d['voltage_min_ticks']*(V//U);ceil=d['voltage_max_ticks']*(V//U)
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
        if fixed:
            return None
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


def _decision(sol, name, shape, upper=None):
    arr = np.asarray(sol[name])
    if arr.shape != shape or arr.dtype.kind not in 'iu':
        raise ValueError(f'{name} must be an integer array of shape {shape}')
    if int(arr.min()) < 0 or (upper is not None and int(arr.max()) > upper):
        raise ValueError(f'{name} is outside its domain')
    # For H001 the fixed dimensions, impedances and loads keep all int64
    # products safe at this scale. Larger prices or currents are evaluated
    # using Python integers, never a wrapping conversion from uint64.
    return arr.astype(object if int(arr.max()) > 1_000_000 else np.int64, copy=False)


def evaluate_scenarios(d, a, timetable, opps, sol):
    """Replay full H001 recourse with common charging and capacitors."""
    w, n, t = d['scenarios'], d['nodes'], d['periods']
    shape = (w, n, t)
    chains = np.asarray(timetable['chains'])
    if 'chains' in sol and not np.array_equal(_decision(sol, 'chains', chains.shape), chains):
        raise ValueError('Unexpected trip chains for the fixed minimum fleet')
    charge = _decision(sol, 'charging', chains.shape + (t,), d['per_charger_capacity'])
    sparse_charge = [[[(int(h), int(slot[h])) for h in np.flatnonzero(slot)]
                      for slot in row] for row in charge]
    bus = check_charging(d, a, opps, sparse_charge)
    if 'bus' in sol and not np.array_equal(_decision(sol, 'bus', (n, t)), bus):
        raise ValueError('Bus load does not match common charging decisions')
    capacitors = _decision(sol, 'capacitor', (n, t), 256)
    pv = _decision(sol, 'pv', shape, int(a['pv'].max()))
    if np.any(pv > a['pv']):
        raise ValueError('PV exceeds available power')
    offer = _decision(sol, 'offer', (w, d['aggregators'], t))
    cut = _decision(sol, 'cut', shape, int(a['base'].max()) // 2)
    shift = _decision(sol, 'shift', shape, int(a['base'].max()) // 2)
    base = a['base'].astype(np.int64)
    if d['unserved_compensation'] <= 0 or np.any(base % 2) or np.any(base.sum(axis=1) % 4):
        raise ValueError('Unexpected response domain for H001')
    cap, day = base // 2, base.sum(axis=1) // 4
    total = cut.sum(axis=2)
    if np.any(cut > cap) or np.any(shift > cap) or np.any(total > day):
        raise ValueError('Hourly or daily response limit exceeded')
    # Matching all cuts by shifts is always possible (shift = cut) and
    # any shortage is strictly penalized in the lower-level objective.
    if not np.array_equal(total, shift.sum(axis=2)):
        raise ValueError('The response leaves a shortage or shifts more than the cuts')

    # One common price per aggregator, scenario and period. For each
    # customer the unused marginal value gives a dual certificate, including
    # ties. It does not prescribe which optimal cut or shift the leader uses.
    paid = offer[:, a['supplier'], :]
    profit = paid - a['compensation']
    theta = np.maximum(0, np.where(cut < cap, profit, 0).max(axis=2))
    primal = (profit * cut).sum(axis=2)
    dual = theta * day + (cap * np.maximum(0, profit - theta[:, :, None])).sum(axis=2)
    if not np.array_equal(primal, dual):
        raise ValueError('A follower response is not optimal for the submitted prices')

    p = base + bus + shift - cut - pv
    q = np.broadcast_to(a['reactive'] - capacitors, shape)
    current = _decision(sol, 'current', shape) if 'current' in sol else None
    if network(d, a, p, q, current) is None:
        raise ValueError('Unverified feeder balances, voltages or current cones')
    market = (a['price'][:, None, :] * p).sum()
    payments = (paid * cut).sum()
    return Fraction(int(market) + int(payments), w * U)

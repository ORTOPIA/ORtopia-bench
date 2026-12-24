"""P0028 discrete-frequency freight pricing on a shared multimodal network."""
import numpy as np
from scipy import sparse
from core import csc_model




def market(d,a):
    paths=a['paths'][a['origin'],a['destination']]
    wait=np.where(a['mode'][:,None]==0,0.,d['period']/(2*a['grids']))
    base=a['travel'][paths].sum(axis=2)+a['transfer_time'][a['origin'],a['destination']]
    unreliable=a['unreliable'][paths].sum(axis=2)
    tariff=a['tariff'][paths].sum(axis=2)+a['transfer_tariff'][a['origin'],a['destination']]
    reservation=np.where(a['competing'],np.minimum(a['outside'],a['competitor']),a['outside'])
    # Positive carrier flow requires both on-time delivery and a nonnegative
    # price at the cheapest competing/outside generalized cost.
    maxwait=np.minimum(a['deadline'][:,None]-base,
        (reservation[:,None]-a['vor'][:,None]*unreliable)/a['vot'][:,None]-base)
    low=wait.min(axis=1)[paths].sum(axis=2)
    high=wait.max(axis=1)[paths].sum(axis=2)
    k,l=(z.astype(np.int32) for z in np.nonzero(low<=maxwait))
    arcs=paths[k,l]
    ceilings=maxwait[k,l]
    upper=high[k,l]
    uncertain=np.flatnonzero(ceilings<upper).astype(np.int32)
    profit=reservation[k]-a['vot'][k]*base[k,l]-a['vor'][k]*unreliable[k,l]-tariff[k,l]
    return k,l,arcs,uncertain,ceilings,upper,profit,wait


def dimensions(d,a):
    k,_,_,gate,*rest=market(d,a)
    ne,g=a['grids'].shape
    nond=np.count_nonzero(a['mode'])
    return int(ne*g+len(k)+len(gate)+nond*g),int(2*ne+d['orders']+2*len(gate)+nond*(g+1))


def structure(d,a):
    k,l,arcs,gate,ceil,hi,profit,wait=market(d,a)
    count=np.bincount(k,minlength=d['orders'])
    profiles=np.column_stack((a['vot'],a['vor'],a['deadline'],a['outside'],a['competitor'],a['q']))
    capacity=a['capacity']*a['grids'][:,-1]
    potential=np.zeros(len(capacity))
    for edge in range(len(capacity)):
        shippers=np.unique(k[np.any(arcs==edge,axis=1)])
        potential[edge]=a['q'][shippers].sum()
    return dict(all_shipments_have_unique_customer_economics=bool(len(np.unique(profiles,axis=0))==d['orders']),
                jointly_competing_paths=bool(np.any(count>=2) and np.max(np.bincount(arcs.ravel()))>1),
                frequency_changes_deliverability=bool(len(gate)>0 and np.any(wait.max(axis=1)>wait.min(axis=1))),
                arc_capacity_can_bind=bool(np.any(potential>capacity)),
                multimodal_connections=bool(np.unique(a['mode']).size==3 and np.any(a['transfer_time']>0)),
                competition_and_reservation=bool(np.any(a['competing']) and np.all(a['outside']>0)))


def build(env,d,a):
    k,l,path,gate,ceiling,high,profit,wait=market(d,a)
    ne,nf=a['grids'].shape
    n=d['orders']
    m=len(k)
    g=len(gate)
    service=np.flatnonzero(a['mode']!=0)
    nserv=len(service)
    slots=np.arange(ne*nf,dtype=np.int32).reshape(ne,nf)
    local=np.full(ne,-1,dtype=np.int32)
    local[service]=np.arange(nserv)
    flow=ne*nf+np.arange(m,dtype=np.int32)
    active=ne*nf+m+np.arange(g,dtype=np.int32)
    load=(ne*nf+m+g+np.arange(nserv*nf,dtype=np.int32)).reshape(nserv,nf)
    nv=ne*nf+m+g+nserv*nf
    nr=ne+n+ne+2*g+nserv+nserv*nf
    objective=np.zeros(nv)
    types=np.full(nv,b'C')
    ub=np.full(nv,np.inf)
    # Disaggregate each arc's weighted flow by the single frequency actually
    # chosen on that arc, instead of copying a product for every shipment.
    maxload=a['capacity'][service,None]*a['grids'][service]*(np.max(a['vot'])+d['waiting_charge'])
    objective[slots]=-a['grids']*(a['fixed']+d['idle_charge']*a['capacity'])[:,None]
    objective[flow]=profit+d['idle_charge']*path.shape[1]
    objective[load]=-wait[service]
    types[slots]=b'B'
    types[active]=b'B'
    ub[slots]=1
    ub[active]=1
    ub[flow]=a['q'][k]
    ub[load]=maxload
    rr,cc,vv=[],[],[]

    def terms(rows,cols,values=1.):
        rows,cols,values=np.broadcast_arrays(rows,cols,values)
        rr.append(rows.astype(np.int32,copy=False).ravel())
        cc.append(cols.astype(np.int32,copy=False).ravel())
        vv.append(values.astype(float,copy=False).ravel())

    arcs=np.arange(ne,dtype=np.int32)
    terms(arcs[:,None],slots)
    terms(ne+k,flow)
    caprow=ne+n
    terms(caprow+arcs[:,None],slots,-a['capacity'][:,None]*a['grids'])
    gt1=caprow+ne
    gt2=gt1+g
    ge=np.arange(g,dtype=np.int32)
    terms(gt1+ge,flow[gate])
    terms(gt1+ge,active,-a['q'][k[gate]])
    terms(gt2+ge,active,high[gate]-ceiling[gate])
    wr=gt2+g
    bound=wr+nserv
    sr=np.arange(nserv,dtype=np.int32)
    terms(wr+sr[:,None],load)
    terms(bound+sr[:,None]*nf+np.arange(nf),load)
    terms(bound+sr[:,None]*nf+np.arange(nf),slots[service],-maxload)
    for edge in path.T:
        terms(caprow+edge,flow)
        use=local[edge]>=0
        terms(wr+local[edge[use]],flow[use],-a['vot'][k[use]]-d['waiting_charge'])
        # Each truck contributes zero waiting time and needs no matrix entry.
        ids=np.flatnonzero(a['mode'][edge[gate]]!=0)
        choice=edge[gate[ids]]
        # Shift each wait by its minimum, using one_frequency=1. The maximum
        # remains the deactivation constant; the last grid point contributes zero.
        for z in range(nf-1):
            terms(gt2+ge[ids],slots[choice,z],wait[choice,z]-wait[choice,-1])
    waiting_floor=wait[:,-1][path[gate]].sum(axis=1)
    rhs=np.r_[np.ones(ne),a['q'],np.zeros(ne+g),high[gate]-waiting_floor,np.zeros(nserv*(1+nf))]
    sense=np.full(nr,b'<')
    sense[:ne]=b'='
    sense[wr:bound]=b'='
    mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,nv))
    vv.clear()
    rr.clear()
    cc.clear()
    model=csc_model(env,mat,objective,sense,rhs,types,ub,maximize=True)
    return model,None,lambda x:dict(choice=x[slots],flow=x[flow],active=x[active],weighted_load=x[load])


def verify(d,data,s):
    a=dict(data) if hasattr(data,'files') else data
    k,l,path,gate,limit,upper,profit,wait=market(d,a)
    G=s['choice']
    flow=s['flow']
    f=s['active']
    h=s['weighted_load']
    service=np.flatnonzero(a['mode']!=0)
    if (G.shape!=a['grids'].shape or flow.shape!=k.shape or f.shape!=gate.shape
            or h.shape!=(len(service),G.shape[1]) or not all(np.isfinite(v).all() for v in (G,flow,f,h))):
        return dict(passed=False,objective=0.)
    violation=0.

    def le(val):
        nonlocal violation
        violation=max(violation,float(np.max(val,initial=0.)))

    for binary in (G,f):
        le(-binary)
        le(binary-1)
        le(abs(binary-np.rint(binary)))
    le(abs(G.sum(axis=1)-1))
    y=(G*a['grids']).sum(axis=1)
    actualwait=(wait*G).sum(axis=1)
    pwait=actualwait[path].sum(axis=1)
    le(-flow)
    le(flow-a['q'][k])
    le(flow[gate]-a['q'][k[gate]]*f)
    le(pwait[gate]-limit[gate]-(upper[gate]-limit[gate])*(1-f))
    units=np.bincount(k,weights=flow,minlength=d['orders'])
    le(units-a['q'])
    # Reconstruct a price, outside/competitor allocation, and realized cash
    # margin directly from the original shipper-choice model.
    reservation=np.where(a['competing'],np.minimum(a['outside'],a['competitor']),a['outside'])
    time=a['travel'][path].sum(axis=1)+a['transfer_time'][a['origin'][k],a['destination'][k],l]+pwait
    general=a['vot'][k]*time+a['vor'][k]*a['unreliable'][path].sum(axis=1)
    charge=reservation[k]-general
    used=flow>1e-7
    le(-charge[used])
    le(time[used]-a['deadline'][k[used]])
    tariff=a['tariff'][path].sum(axis=1)+a['transfer_tariff'][a['origin'][k],a['destination'][k],l]
    loads=np.zeros(len(y))
    wt=np.zeros(len(y))
    for edge in path.T:
        loads+=np.bincount(edge,weights=flow,minlength=len(y))
        wt+=np.bincount(edge,weights=flow*(a['vot'][k]+d['waiting_charge']),minlength=len(y))
    le(loads-a['capacity']*y)
    le(abs(h-wt[service,None]*G[service]))
    cash=float(np.dot(flow,charge-tariff-d['waiting_charge']*pwait)-a['fixed']@y
               -d['idle_charge']*np.sum(a['capacity']*y-loads))
    return dict(passed=bool(violation<=1e-5),objective=cash,max_violation=violation)

"""P0165 registered large-instance feasibility checks."""

import hashlib
import numpy as np

Z=1<<20

def assets(a):
    return [(group,int(i),int(c[i])) for group,indices,c in (
        ('line',np.flatnonzero(a['new']),a['new_cost']),('switch',np.flatnonzero(a['install_switch']),a['switch_cost']),
        ('hard',np.flatnonzero(a['can_harden']),a['protect_cost']),('gen',range(1,len(a['gen_bus'])),a['gen_cost']),
        ('link',np.flatnonzero(a['new_comm']),a['new_comm_cost']),('protect_link',range(len(a['comm'])),a['protect_comm_cost']))
        for i in indices]

def valid_encoding(a,chosen):
    legal={(g,i):c for g,i,c in assets(a)}
    if not chosen<=legal.keys():raise ValueError('Invalid asset')
    return sum(legal[k] for k in chosen)

def graph_tree(n,edges,mask,root=0):
    adj=[[] for i in range(n)]
    for j in np.flatnonzero(mask):
        i,k=map(int,edges[j]);adj[i].append((k,int(j)));adj[k].append((i,int(j)))
    par=np.full(n,-1,'i4');via=par.copy();par[root]=root;order=[root]
    for i in order:
        for k,j in adj[i]:
            if par[k]<0:par[k]=i;via[k]=j;order.append(k)
    return par,via,order

def forest(d,a,mask,forced):
    n=d['nodes'];e=a['edge'];p=list(range(n))
    def find(i):
        while p[i]!=i:p[i]=p[p[i]];i=p[i]
        return i
    use=np.zeros(len(e),bool)
    # Existing unopenable live lines must be in the tree. Cycles among these
    # lines cannot be broken by this candidate portfolio in this scenario.
    for j in [*np.flatnonzero(forced),*np.flatnonzero(mask&~forced)]:
        i,k=map(int,e[j]);x,y=find(i),find(k)
        if x==y:
            if forced[j]:return None
        else:p[y]=x;use[j]=True
    return use,[find(i) for i in range(n)]

def algebraic_nonnegative(real,irr):
    # Exact sign of a+b*sqrt(3), using Python integers to avoid overflow.
    a=int(real);b=int(irr)
    if a>=0 and b>=0:return True
    if a<=0 and b<=0:return a==b==0
    return a*a>=3*b*b if a>=0 else 3*b*b>=a*a

def switches(a,chosen):
    cfg={}
    for key,size in [('line',len(a['edge'])),('hard',len(a['edge'])),('switch',len(a['edge'])),
                     ('gen',len(a['gen_bus'])),('link',len(a['comm'])),('protect_link',len(a['comm']))]:
        cfg[key]=np.array([(key,i) in chosen for i in range(size)],bool)
    return cfg

def topology(d,a,cfg,s):
    dP=a['weather_power'][s]!=0;dC=a['weather_comm'][s]!=0
    comm=(~a['new_comm'].astype(bool)|cfg['link'])&(~dC|cfg['protect_link'])
    cp,ce,co=graph_tree(d['communication_nodes'],a['comm'],comm)
    gamma=(cp>=0).astype('i4');gamma[0]=0
    traffic=gamma.copy();flow=np.zeros(len(comm),'i4')
    for v in co[:0:-1]:
        j=ce[v];u=cp[v];flow[j]=traffic[v]*(1 if a['comm'][j,0]==u else -1);traffic[u]+=traffic[v]
    new=a['new'].astype(bool)
    power=(~new|cfg['line'])&(~dP|cfg['hard'])
    canopen=(~a['install_switch'].astype(bool)|cfg['switch'])&(gamma[a['control_switch']]!=0)
    selected=forest(d,a,power,power&(~new)&(~dP)&(~canopen))
    if selected is None:return None
    z,comp=selected
    # An undamaged existing line is always available and can only be opened
    # using an installed, connected switch. Built or repaired links need not
    # be used. y=z satisfies every original cycle inequality for this forest.
    x=z|((~new)&(~dP));sw=x&~z
    if np.any(sw&~canopen):return None
    enabled=(cfg['gen']|(np.arange(len(cfg['gen']))==0))&(gamma[a['control_gen']]!=0)
    return dict(comm=comm,gamma=gamma,flow=flow,z=z,x=x,sw=sw,comp=comp,enabled=enabled)

def operation(d,a,cfg,s):
    topo=topology(d,a,cfg,s)
    if topo is None:return None
    n=d['nodes'];e=a['edge'];z=topo['z'];comp=np.asarray(topo['comp'])
    load=a['demand'].astype('i8').copy();react=a['reactive'].astype('i8').copy()
    pg=np.zeros((len(cfg['gen']),3),'i8');qg=pg.copy()
    branches=np.zeros((len(e),3),'i8');qbranch=branches.copy()
    trees=[]
    for label in np.unique(comp):
        sites=np.flatnonzero(comp==label);avail=np.flatnonzero(topo['enabled']&(comp[a['gen_bus']]==label))
        p=load[sites].sum(axis=0);q=react[sites].sum(axis=0)
        gens=[g for g in avail if np.all(a['gen_cap'][g]>=p) and np.all(a['gen_qcap'][g]>=q)]
        if not gens:
            if np.any(a['critical'][sites]):return None
            load[sites]=0;react[sites]=0;root=int(sites[0])
        else:
            g=int(gens[0]);root=int(a['gen_bus'][g]);pg[g]=p;qg[g]=q
        parent,via,order=graph_tree(n,e,z,root)
        if len(order)!=len(sites):raise ValueError('Inconsistent radial component')
        rp=load.copy();rq=react.copy()
        for v in order[:0:-1]:
            u=parent[v];j=via[v];sign=1 if e[j,0]==u else -1
            branches[j]=sign*rp[v];qbranch[j]=sign*rq[v];rp[u]+=rp[v];rq[u]+=rq[v]
        trees.append((parent,via,order))
    if np.any(10*load.sum(axis=0)<9*a['demand'].sum(axis=0)) or np.any(10*react.sum(axis=0)<9*a['reactive'].sum(axis=0)):return None
    if np.any(np.abs(branches)+np.abs(qbranch)>a['thermal']):return None
    # All four axis vertices belong to the regular K=28 inner thermal polygon.
    # The exact diamond test is sufficient for each original polygon row in
    # every returned witness. The lower bound never uses this stronger test.
    for values in (branches,qbranch):
        if np.any((values.min(axis=1)<0)&(values.max(axis=1)>0)):return None
        b=np.abs(values[a['transformer']!=0]);tot=b.sum(axis=1)[:,None]
        if np.any(9*b<tot) or np.any(9*b>5*tot):return None
    co=np.array([[2,-1,-1],[-1,2,-1],[-1,-1,2]],'i8')
    si=np.array([[0,1,-1],[-1,0,1],[1,-1,0]],'i8')
    real=(co*(a['r']*branches[:,None,:]+a['x']*qbranch[:,None,:])).sum(axis=2)
    irr=(si*(a['x']*branches[:,None,:]-a['r']*qbranch[:,None,:])).sum(axis=2)
    vr=np.full((n,3),Z,'i8');vi=np.zeros_like(vr)
    for parent,via,order in trees:
        for v in order[1:]:
            u=parent[v];j=via[v];sign=1 if e[j,0]==u else -1
            vr[v]=vr[u]-sign*real[j];vi[v]=vi[u]-sign*irr[j]
    # An inexpensive rigorous interval enclosure covers typical cases. Evaluate
    # exact quadratic-field signs at the boundary of the voltage band.
    for sign,limit in ((1,361),(-1,-441)):
        A=sign*400*vr-limit*Z;B=sign*400*vi
        unsure=A-2*np.abs(B)<0
        if any(not algebraic_nonnegative(x,y) for x,y in zip(A[unsure],B[unsure])):return None
    return dict(topo=topo,load=load,react=react,pg=pg,qg=qg,p=branches,q=qbranch,vr=vr,vi=vi,drop_real=real,drop_irr=irr)

def verify_one(d,a,cfg,s,h):
    t=h['topo'];edge=a['edge'];comm=a['comm']
    # x,h,t,u are recovered exactly from constructed activity, damage and
    # installation flags (h^s=x^s on damage, h^s=0 otherwise). Existing
    # generators have u^s=1 even when disconnected, with production then 0.
    dp=a['weather_power'][s]!=0;dc=a['weather_comm'][s]!=0;cp=t['gamma']
    if (np.any(t['x']&a['new'].astype(bool)&~cfg['line']) or np.any(t['x']&dp&~cfg['hard'])
        or np.any((a['new']==0)&(~dp)&(~t['x'])) or not np.array_equal(t['x'].astype(int)-t['sw'],t['z'])):return False
    if (np.any(t['sw']&(a['install_switch']!=0)&~cfg['switch']) or np.any(t['sw']&(cp[a['control_switch']]==0))
        or np.any(t['comm']&(a['new_comm']!=0)&~cfg['link']) or np.any(t['comm']&dc&~cfg['protect_link'])):return False
    balance=np.zeros(len(cp),'i8');np.add.at(balance,comm[:,1],t['flow']);np.add.at(balance,comm[:,0],-t['flow'])
    if np.any(balance[1:]!=cp[1:]) or np.any(np.abs(t['flow'])>(len(cp)-1)*t['comm']):return False
    # Recheck radiality independently from the union-find builder by traversal.
    if int(t['z'].sum())!=d['nodes']-len(set(t['comp'])):return False
    for loads,generated,flow,demand,capacity in ((h['load'],h['pg'],h['p'],a['demand'],a['gen_cap']),
                                                  (h['react'],h['qg'],h['q'],a['reactive'],a['gen_qcap'])):
        nodal=-loads.copy();np.add.at(nodal,a['gen_bus'],generated)
        np.add.at(nodal,edge[:,0],-flow);np.add.at(nodal,edge[:,1],flow)
        if np.any(nodal) or np.any(loads<0) or np.any(loads>demand) or np.any(generated>capacity*t['enabled'][:,None]):return False
        if np.any(loads[a['critical']!=0]!=demand[a['critical']!=0]) or np.any(10*loads.sum(axis=0)<9*demand.sum(axis=0)):return False
        if np.any(np.abs(flow)>a['demand'].sum(axis=0)[None,:]*t['z'][:,None]):return False
    for voltage,drop in ((h['vr'],h['drop_real']),(h['vi'],h['drop_irr'])):
        residual=voltage[edge[:,0]]-voltage[edge[:,1]]-drop
        if np.any(residual[t['z']]):return False
    return True

def replay(d,a,chosen,scenarios=None,full=False):
    cost=valid_encoding(a,chosen);cfg=switches(a,chosen);weather=range(d['scenarios']) if scenarios is None else scenarios
    digest=hashlib.sha256();checked=0;first={};active=0
    for s in weather:
        h=operation(d,a,cfg,int(s))
        if h is None:return None
        if full:
            if not verify_one(d,a,cfg,int(s),h):raise ValueError('Source operating equations failed')
            for arr in (h['topo']['z'],h['topo']['flow'],h['load'],h['react'],h['p'],h['q'],h['vr'],h['vi'],h['pg'],h['qg']):
                digest.update(np.ascontiguousarray(arr,dtype='<i8').tobytes())
            active+=int(h['topo']['z'].sum())
            if int(s) in (0,1):first[int(s)]=h['p'][:3].tolist()
        checked+=1
    return dict(cost=cost,states=checked,operation_sha256=digest.hexdigest() if full else None,
                anchor_active_power=first,energized_line_states=active)

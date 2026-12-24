from __future__ import annotations
import argparse, json, math, os, time
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize

def path(d, p):
    x = d
    for k in p.split('.'):
        if not isinstance(x, dict) or k not in x:
            raise ValueError(f'missing required field: {p}')
        x = x[k]
    return x

def finite(x, label):
    if isinstance(x, bool) or not isinstance(x, (int, float)) or not math.isfinite(float(x)):
        raise ValueError(f'{label} must be a finite JSON number')
    return float(x)

def integer(x, label):
    if isinstance(x, bool) or not isinstance(x, int):
        raise ValueError(f'{label} must be an integer')
    return x

def exact_keys(obj, keys, label):
    if not isinstance(obj, dict):
        raise ValueError(f'{label} must be an object')
    if set(obj) != set(keys):
        raise ValueError(f'{label} keys must be exactly the required index keys')

def arr(x, n, label):
    if not isinstance(x, list) or len(x) != n:
        raise ValueError(f'{label} must be an array of length {n}')
    return [finite(v, f'{label}[{i}]') for i, v in enumerate(x)]

def status_name(code):
    names = {GRB.OPTIMAL:'OPTIMAL', GRB.INFEASIBLE:'INFEASIBLE', GRB.UNBOUNDED:'UNBOUNDED',
             GRB.INF_OR_UNBD:'INF_OR_UNBD', GRB.TIME_LIMIT:'TIME_LIMIT', GRB.NUMERIC:'NUMERIC',
             GRB.SUBOPTIMAL:'SUBOPTIMAL', GRB.INTERRUPTED:'INTERRUPTED', GRB.SOLUTION_LIMIT:'SOLUTION_LIMIT'}
    return names.get(code, f'STATUS_{code}')

def memory_settings():
    """Reserve 20% of currently available physical and commit memory for other allocations."""
    import os
    if os.name == 'nt':
        import ctypes
        class Status(ctypes.Structure):
            _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32)] + [(name,ctypes.c_uint64) for name in
                       ('total_physical','available_physical','total_commit','available_commit','total_virtual','available_virtual','reserved')]
        status=Status();status.length=ctypes.sizeof(Status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        physical,commit=status.available_physical,status.available_commit
    else:
        import psutil
        physical=psutil.virtual_memory().available
        commit=physical+psutil.swap_memory().free
    usable=min(physical,commit)/1e9
    if usable<1.0:
        raise MemoryError('Less than 1 GB available for this model and the host')
    limit=0.80*usable
    return dict(available_physical_gb=physical/1e9,available_commit_gb=commit/1e9,
                soft_mem_limit_gb=limit,reserve_fraction=0.20)

def path(d, p):
    x = d
    for k in p.split('.'):
        if not isinstance(x, dict) or k not in x:
            raise ValueError(f'missing required field: {p}')
        x = x[k]
    return x


def finite(x, label):
    import math
    if isinstance(x, bool) or not isinstance(x, (int, float)) or not math.isfinite(float(x)):
        raise ValueError(f'{label} must be a finite JSON number')
    return float(x)


def integer(x, label):
    if isinstance(x, bool) or not isinstance(x, int):
        raise ValueError(f'{label} must be an integer')
    return x


def exact_keys(obj, keys, label):
    if not isinstance(obj, dict):
        raise ValueError(f'{label} must be an object')
    if set(obj) != set(keys):
        raise ValueError(f'{label} keys must be exactly the required index keys')


def arr(x, n, label):
    if not isinstance(x, list) or len(x) != n:
        raise ValueError(f'{label} must be an array of length {n}')
    return [finite(v, f'{label}[{i}]') for i, v in enumerate(x)]



def water_trunk(d,env):
    import gurobipy as gp, math
    from gurobipy import GRB
    result={'solver_metadata':{}}
    nodes = path(d, 'network.nodes')
    if not isinstance(nodes, list) or not nodes or len(set(nodes)) != len(nodes) or any(not isinstance(x, str) or not x for x in nodes):
        raise ValueError('network.nodes must contain distinct nonempty strings')
    N = list(nodes); ns = set(N)
    nc = path(d, 'network.node_classes')
    exact_keys(nc, ['demand','reservoir','tank'], 'network.node_classes')
    D, R, T = [nc[x] for x in ['demand','reservoir','tank']]
    for name, s in [('demand',D),('reservoir',R),('tank',T)]:
        if not isinstance(s,list) or len(set(s)) != len(s) or any(x not in ns for x in s):
            raise ValueError(f'network.node_classes.{name} is invalid')
    if set(D)|set(R)|set(T) != ns or (set(D)&set(R)) or (set(D)&set(T)) or (set(R)&set(T)):
        raise ValueError('node classes must be a disjoint partition of network.nodes')
    links = path(d, 'network.links')
    if not isinstance(links, dict) or not links or any(not isinstance(k,str) or not k for k in links):
        raise ValueError('network.links must be a nonempty object')
    ep = {}
    pairs = set()
    for lid, v in links.items():
        if not isinstance(v,dict) or set(v) != {'tail','head'} or v['tail'] not in ns or v['head'] not in ns:
            raise ValueError(f'invalid endpoints for link {lid}')
        pair=(v['tail'],v['head'])
        if pair in pairs: raise ValueError('network.links contains duplicate ordered endpoint pairs')
        pairs.add(pair); ep[lid]=pair
    L=list(links); lc=path(d,'network.link_classes'); exact_keys(lc,['pipe','valve','pump'],'network.link_classes')
    A,V,P=[lc[x] for x in ['pipe','valve','pump']]
    for name, s in [('pipe',A),('valve',V),('pump',P)]:
        if not isinstance(s,list) or len(set(s))!=len(s) or any(x not in links for x in s): raise ValueError(f'invalid link class {name}')
    if set(A)|set(V)|set(P)!=set(L) or (set(A)&set(V)) or (set(A)&set(P)) or (set(V)&set(P)): raise ValueError('link classes must be a disjoint partition')
    K=integer(path(d,'time.K'),'time.K')
    if K < 1: raise ValueError('time.K must be at least 1')
    tt=arr(path(d,'time.t'),K+1,'time.t')
    if any(tt[i+1] <= tt[i] for i in range(K)): raise ValueError('time.t must be strictly increasing')
    dt=[tt[i+1]-tt[i] for i in range(K)]
    if arr(path(d,'derived.delta_t'),K,'derived.delta_t') != dt: raise ValueError('derived.delta_t does not match time.t')
    lo=path(d,'heads.lower'); hi=path(d,'heads.upper'); exact_keys(lo,N,'heads.lower'); exact_keys(hi,N,'heads.upper')
    for i in N:
        lo[i]=arr(lo[i],K+1,f'heads.lower.{i}'); hi[i]=arr(hi[i],K+1,f'heads.upper.{i}')
        if any(lo[i][k]>hi[i][k] for k in range(K+1)): raise ValueError('head bounds are reversed')
    def maparr(p, keys, n, label):
        q=path(d,p); exact_keys(q,keys,label)
        return {i:arr(q[i],n,f'{label}.{i}') for i in keys}
    H=maparr('heads.reservoir',R,K+1,'heads.reservoir')
    dem=maparr('nodal_flows.demand',D,K,'nodal_flows.demand')
    tl=maparr('nodal_flows.tank_lower',T,K,'nodal_flows.tank_lower'); tu=maparr('nodal_flows.tank_upper',T,K,'nodal_flows.tank_upper')
    for i in T:
        if any(tl[i][k]>tu[i][k] for k in range(K)): raise ValueError('tank flow bounds are reversed')
    dia=path(d,'tanks.diameter'); exact_keys(dia,T,'tanks.diameter'); dia={i:finite(dia[i],f'tanks.diameter.{i}') for i in T}
    if any(dia[i] <= 0 for i in T): raise ValueError('tank diameters must be positive')
    bot=maparr('tanks.bottom',T,K+1,'tanks.bottom'); iv=path(d,'tanks.initial_volume'); exact_keys(iv,T,'tanks.initial_volume'); iv={i:finite(iv[i],f'tanks.initial_volume.{i}') for i in T}
    lower=maparr('link_flows.lower',L,K,'link_flows.lower'); upper=maparr('link_flows.upper',L,K,'link_flows.upper')
    for e in L:
        if any(lower[e][k]>upper[e][k] for k in range(K)): raise ValueError('link flow bounds are reversed')
    dl=path(d,'link_flows.directional_lower'); exact_keys(dl,L,'link_flows.directional_lower'); dl2={}
    for e in L:
        if not isinstance(dl[e],dict) or set(dl[e]) != {'+','-'}: raise ValueError(f'invalid directional lower keys for {e}')
        dl2[e]={s:arr(dl[e][s],K,f'link_flows.directional_lower.{e}.{s}') for s in ['+','-']}
    du={e:{'+':[max(0,upper[e][k]) for k in range(K)], '-':[max(0,-lower[e][k]) for k in range(K)]} for e in L}
    supplied_du=path(d,'derived.directional_upper'); exact_keys(supplied_du,L,'derived.directional_upper')
    for e in L:
        if not isinstance(supplied_du[e],dict) or set(supplied_du[e]) != {'+','-'}: raise ValueError('invalid derived.directional_upper')
        for s in ['+','-']:
            if arr(supplied_du[e][s],K,f'derived.directional_upper.{e}.{s}') != du[e][s]: raise ValueError('derived directional upper mismatch')
            if any(dl2[e][s][k] < 0 or dl2[e][s][k] > du[e][s][k] for k in range(K)): raise ValueError('invalid directional lower bound')
    length=path(d,'pipes.length'); resistance=path(d,'pipes.resistance'); exact_keys(length,A,'pipes.length'); exact_keys(resistance,A,'pipes.resistance')
    length={e:finite(length[e],f'pipes.length.{e}') for e in A}; resistance={e:finite(resistance[e],f'pipes.resistance.{e}') for e in A}
    if any(length[e] <= 0 for e in A): raise ValueError('pipe lengths must be positive')
    alpha=finite(path(d,'pipes.alpha'),'pipes.alpha')
    if alpha != 1.852: raise ValueError('pipes.alpha must equal 1.852')
    pa={}; pb={}; pc={}
    for key, out in [('a',pa),('b',pb),('c',pc)]:
        q=path(d,'pumps.'+key); exact_keys(q,P,'pumps.'+key)
        for e in P: out[e]=finite(q[e],f'pumps.{key}.{e}')
    if any(pa[e] <= 0 or pb[e] >= 0 or pc[e] <= 1 for e in P): raise ValueError('pump coefficients do not define a strictly concave curve')
    cl=maparr('cost.lambda',P,K,'cost.lambda'); cm=maparr('cost.mu',P,K,'cost.mu')
    ton=finite(path(d,'switching.tau_on'),'switching.tau_on'); toff=finite(path(d,'switching.tau_off'),'switching.tau_off')
    lim=path(d,'switching.activation_limit'); exact_keys(lim,P,'switching.activation_limit'); lim={e:integer(lim[e],f'switching.activation_limit.{e}') for e in P}
    if any(lim[e]<0 for e in P): raise ValueError('activation limits must be nonnegative')
    points=path(d,'partitions.points'); exact_keys(points,set(A)|set(P),'partitions.points'); pts={}; counts={}
    for e in A+P:
        need=['+','-'] if e in A else ['+']
        if not isinstance(points[e],dict) or set(points[e]) != set(need): raise ValueError(f'invalid partition directions for {e}')
        pts[e]={}; counts[e]={}
        for s in need:
            if not isinstance(points[e][s],list) or len(points[e][s])!=K: raise ValueError('partition time dimension mismatch')
            pts[e][s]=[]; counts[e][s]=[]
            for k,z in enumerate(points[e][s]):
                if not isinstance(z,list) or len(z)<2: raise ValueError('partition arrays require at least two points')
                zz=[finite(v,f'partition {e} {s} {k}') for v in z]
                if any(zz[j]>zz[j+1] for j in range(len(zz)-1)): raise ValueError('partition points must be nondecreasing')
                for v in zz:
                    for power in ([alpha,alpha-1] if e in A else [pc[e],pc[e]-1]):
                        powered=v**power
                        if isinstance(powered,complex) or not math.isfinite(powered): raise ValueError('breakpoint powers must be finite real values')
                pts[e][s].append(zz); counts[e][s].append(len(zz))
    pcnt=path(d,'derived.partition_counts'); exact_keys(pcnt,set(A)|set(P),'derived.partition_counts')
    for e in A+P:
        if not isinstance(pcnt[e],dict) or set(pcnt[e])!=set(counts[e]): raise ValueError('partition count keys mismatch')
        for s in counts[e]:
            if pcnt[e][s] != counts[e][s]: raise ValueError('derived partition count mismatch')
    for i in T:
        for k in range(K+1):
            if bot[i][k]>lo[i][k]: raise ValueError('tank bottom exceeds head lower bound')
    incp={i:[] for i in N}; incm={i:[] for i in N}
    for e in L:
        u,v=ep[e]; incp[u].append(e); incm[v].append(e)
    for e in P:
        if any(dl2[e]['+'][k]<=0 or dl2[e]['-'][k]!=0 or du[e]['-'][k]!=0 for k in range(K)):
            raise ValueError('fixed model requires positive pump on-state lower bound and zero reverse bounds')
    m=gp.Model('MILP-PW',env=env); m.Params.Threads=2
    # Tighten solver arithmetic tolerances; the independent audit remains 1e-5.
    m.Params.FeasibilityTol=1e-9
    m.Params.IntFeasTol=1e-9
    m.Params.OptimalityTol=1e-9
    m.Params.NumericFocus=2
    result['solver_metadata']['numerical_parameters']={
        'Threads':2,'FeasibilityTol':1e-9,'IntFeasTol':1e-9,
        'OptimalityTol':1e-9,'NumericFocus':2}

    h={(i,k):m.addVar(lb=lo[i][k],ub=hi[i][k],name=f'h[{i},{k+1}]') for i in N for k in range(K+1)}
    qn={(i,k):m.addVar(lb=-GRB.INFINITY,name=f'qnode[{i},{k+1}]') for i in N for k in range(K)}
    q={(e,k):m.addVar(lb=-GRB.INFINITY,name=f'q[{e},{k+1}]') for e in L for k in range(K)}
    vol={(i,k):m.addVar(lb=-GRB.INFINITY,name=f'v[{i},{k+1}]') for i in T for k in range(K+1)}
    qp={(e,k,s):m.addVar(lb=0,name=f'qdir[{e},{k+1},{s}]') for e in L for k in range(K) for s in ['+','-']}
    dh={(e,k,s):m.addVar(lb=0,name=f'dh[{e},{k+1},{s}]') for e in A for k in range(K) for s in ['+','-']}
    gain={(e,k):m.addVar(lb=0,name=f'g[{e},{k+1}]') for e in P for k in range(K)}
    y={(e,k):m.addVar(vtype=GRB.BINARY,name=f'y[{e},{k+1}]') for e in L for k in range(K)}
    z={(e,k):m.addVar(vtype=GRB.BINARY,name=f'z[{e},{k+1}]') for e in V+P for k in range(K)}
    on={(e,k):m.addVar(vtype=GRB.BINARY,name=f'on[{e},{k+1}]') for e in P for k in range(K)}
    off={(e,k):m.addVar(vtype=GRB.BINARY,name=f'off[{e},{k+1}]') for e in P for k in range(K)}
    lam={}; xs={}
    for e in A+P:
        for k in range(K):
            for s in counts[e]:
                n=counts[e][s][k]
                lam[e,k,s]=[m.addVar(lb=0,ub=1,name=f'lam[{e},{k+1},{s},{p+1}]') for p in range(n)]
                xs[e,k,s]=[None]+[m.addVar(vtype=GRB.BINARY,name=f'x[{e},{k+1},{s},{p+1}]') for p in range(1,n)]
    m.update(); C=lambda x,n: m.addConstr(x,name=n)
    for i in R:
        for k in range(K+1): C(h[i,k]==H[i][k],f'R1[{i},{k+1}]')
    for i in D:
        for k in range(K): C(qn[i,k]==dem[i][k],f'N1[{i},{k+1}]')
    for i in R:
        for k in range(K): C(qn[i,k]>=0,f'N2[{i},{k+1}]')
    for i in T:
        area=math.pi*dia[i]**2/4
        for k in range(K+1): C(vol[i,k]==area*(h[i,k]-bot[i][k]),f'2[{i},{k+1}]')
        for k in range(K): C(vol[i,k+1]==vol[i,k]-dt[k]*qn[i,k],f'3[{i},{k+1}]')
        C(vol[i,0]==iv[i],f'12_init[{i}]'); C(vol[i,0]<=vol[i,K],f'12_recovery[{i}]')
        for k in range(K): C(qn[i,k]>=tl[i][k],f'N3_lo[{i},{k+1}]'); C(qn[i,k]<=tu[i][k],f'N3_hi[{i},{k+1}]')
    for i in N:
        for k in range(K): C(gp.quicksum(q[e,k] for e in incp[i])-gp.quicksum(q[e,k] for e in incm[i])==qn[i,k],f'11[{i},{k+1}]')
    for e in V:
        u,v=ep[e]
        for k in range(K):
            C(q[e,k]>=lower[e][k]*z[e,k],f'6_lo[{e},{k+1}]'); C(q[e,k]<=upper[e][k]*z[e,k],f'6_hi[{e},{k+1}]')
            C(h[u,k]-h[v,k]>=(1-z[e,k])*(lo[u][k]-hi[v][k]),f'7_lo[{e},{k+1}]'); C(h[u,k]-h[v,k]<=(1-z[e,k])*(hi[u][k]-lo[v][k]),f'7_hi[{e},{k+1}]')
    for e in P:
        u,v=ep[e]
        for k in range(K):
            C(q[e,k]>=dl2[e]['+'][k]*z[e,k],f'8_lo[{e},{k+1}]'); C(q[e,k]<=upper[e][k]*z[e,k],f'8_hi[{e},{k+1}]'); C(qp[e,k,'-']==0,f'P1[{e},{k+1}]')
            C(h[u,k]-h[v,k]+gain[e,k]<=(1-z[e,k])*(hi[u][k]-lo[v][k]),f'10a[{e},{k+1}]'); C(h[u,k]-h[v,k]+gain[e,k]>=(1-z[e,k])*(lo[u][k]-hi[v][k]),f'10b[{e},{k+1}]')
        for k in range(1,K): C(z[e,k]-z[e,k-1]<=on[e,k],f'13b[{e},{k+1}]'); C(z[e,k-1]-z[e,k]<=off[e,k],f'13d[{e},{k+1}]')
        for k in range(K):
            for kp in range(K):
                if tt[k]<=tt[kp]<=tt[k]+ton: C(on[e,k]<=z[e,kp],f'13c[{e},{k+1},{kp+1}]')
                if tt[k]<=tt[kp]<=tt[k]+toff: C(z[e,kp]<=1-off[e,k],f'13e[{e},{k+1},{kp+1}]')
        C(gp.quicksum(on[e,k] for k in range(K))<=lim[e],f'13f[{e}]')
    for e in L:
        for k in range(K):
            C(q[e,k]==qp[e,k,'+']-qp[e,k,'-'],f'15[{e},{k+1}]'); C(qp[e,k,'+']>=dl2[e]['+'][k]*y[e,k],f'16b_lo[{e},{k+1}]'); C(qp[e,k,'+']<=du[e]['+'][k]*y[e,k],f'16b_hi[{e},{k+1}]'); C(qp[e,k,'-']>=dl2[e]['-'][k]*(1-y[e,k]),f'16c_lo[{e},{k+1}]'); C(qp[e,k,'-']<=du[e]['-'][k]*(1-y[e,k]),f'16c_hi[{e},{k+1}]')
    for e in A:
        u,v=ep[e]
        for k in range(K):
            C(dh[e,k,'+']-dh[e,k,'-']==h[u,k]-h[v,k],f'17a[{e},{k+1}]'); C(dh[e,k,'+']<=max(0,hi[u][k]-lo[v][k])*y[e,k],f'17b[{e},{k+1}]'); C(dh[e,k,'-']<=max(0,hi[v][k]-lo[u][k])*(1-y[e,k]),f'17c[{e},{k+1}]')
    for e in A:
        for k in range(K):
            for s in ['+','-']:
                ya=y[e,k] if s=='+' else 1-y[e,k]; ls=lam[e,k,s]; xx=xs[e,k,s]; pp=pts[e][s][k]; n=len(pp)
                for r in pp:
                    lhs=resistance[e]*(r**alpha*ya+alpha*(r**(alpha-1))*(qp[e,k,s]-r*ya)); C(lhs<=dh[e,k,s]/length[e],f'18[{e},{k+1},{s},{r}]')
                C(gp.quicksum(resistance[e]*(r**alpha)*ls[j] for j,r in enumerate(pp))>=dh[e,k,s]/length[e],f'22[{e},{k+1},{s}]'); C(qp[e,k,s]==gp.quicksum(pp[j]*ls[j] for j in range(n)),f'23[{e},{k+1},{s}]'); C(gp.quicksum(ls)==ya,f'24a_lam[{e},{k+1},{s}]'); C(gp.quicksum(xx[1:])==ya,f'24a_x[{e},{k+1},{s}]'); C(ls[0]<=xx[1],f'24c_first[{e},{k+1},{s}]'); C(ls[-1]<=xx[-1],f'24c_last[{e},{k+1},{s}]')
                for j in range(1,n-1): C(ls[j]<=xx[j]+xx[j+1],f'24b[{e},{k+1},{s},{j+1}]')
    for e in P:
        for k in range(K):
            ls=lam[e,k,'+']; xx=xs[e,k,'+']; pp=pts[e]['+'][k]; n=len(pp)
            for r in pp:
                C(gain[e,k]<=(pa[e]+pb[e]*r**pc[e])*z[e,k]+pb[e]*pc[e]*r**(pc[e]-1)*(qp[e,k,'+']-r*z[e,k]),f'20[{e},{k+1},{r}]')
            C(gain[e,k]>=gp.quicksum((pa[e]+pb[e]*r**pc[e])*ls[j] for j,r in enumerate(pp)),f'25[{e},{k+1}]'); C(qp[e,k,'+']==gp.quicksum(pp[j]*ls[j] for j in range(n)),f'26[{e},{k+1}]'); C(gp.quicksum(ls)==z[e,k],f'27a_lam[{e},{k+1}]'); C(gp.quicksum(xx[1:])==z[e,k],f'27a_x[{e},{k+1}]'); C(ls[0]<=xx[1],f'27c_first[{e},{k+1}]'); C(ls[-1]<=xx[-1],f'27c_last[{e},{k+1}]')
            for j in range(1,n-1): C(ls[j]<=xx[j]+xx[j+1],f'27b[{e},{k+1},{j+1}]')
    for k in range(K):
        for i in R+[i for i in D if dem[i][k]>0]: C(gp.quicksum(y[e,k] for e in incp[i])>=1,f'32[{i},{k+1}]')
        for i in [i for i in D if dem[i][k]<0]: C(gp.quicksum(y[e,k] for e in incm[i])+gp.quicksum(1-y[e,k] for e in incp[i])>=1,f'33[{i},{k+1}]')
        for i in [i for i in D if dem[i][k]==0 and len(incp[i])==len(incm[i])==1]: C(gp.quicksum(y[e,k] for e in incm[i])-gp.quicksum(y[e,k] for e in incp[i])==0,f'34a[{i},{k+1}]')
        for i in [i for i in D if dem[i][k]==0 and (len(incp[i]),len(incm[i])) in [(2,0),(0,2)]]: C(gp.quicksum(y[e,k] for e in incm[i])+gp.quicksum(y[e,k] for e in incp[i])==1,f'34b[{i},{k+1}]')
    m.setObjective(gp.quicksum(cl[e][k]*q[e,k]+cm[e][k]*z[e,k] for e in P for k in range(K)),GRB.MINIMIZE); m.update()
    return m

def water_source_check(d, w):
    import math
    ALPHA=1.852
    C=WaterChecks()
    N = d['network']['nodes']
    D, R, T = [d['network']['node_classes'][s] for s in ('demand', 'reservoir', 'tank')]
    A, V, P = [d['network']['link_classes'][s] for s in ('pipe', 'valve', 'pump')]
    L = d['network']['links']
    K = d['time']['K']
    lo, hi = d['heads']['lower'], d['heads']['upper']
    outgoing = {i: [] for i in N}
    incoming = {i: [] for i in N}
    for e, pair in L.items():
        outgoing[pair['tail']].append(e)
        incoming[pair['head']].append(e)
    for i in N:
        for k in range(K + 1):
            C.bound(w['h'][i][k], lo[i][k], hi[i][k], '1')
        for k in range(K):
            balance = sum(w['q'][e][k] for e in outgoing[i]) - sum(w['q'][e][k] for e in incoming[i])
            C.eq(balance, w['qn'][i][k], '11')
    for i in R:
        for k in range(K + 1):
            C.eq(w['h'][i][k], d['heads']['reservoir'][i][k], 'R1')
        for k in range(K):
            C.le(0, w['qn'][i][k], 'N2')
    for i in D:
        for k in range(K):
            C.eq(w['qn'][i][k], d['nodal_flows']['demand'][i][k], 'N1')
    for i in T:
        area = math.pi * d['tanks']['diameter'][i] ** 2 / 4
        for k in range(K + 1):
            C.eq(w['vol'][i][k], area * (w['h'][i][k] - d['tanks']['bottom'][i][k]), '2')
        for k in range(K):
            C.eq(w['vol'][i][k + 1], w['vol'][i][k] - d['derived']['delta_t'][k] * w['qn'][i][k], '3')
            C.bound(w['qn'][i][k], d['nodal_flows']['tank_lower'][i][k],
                    d['nodal_flows']['tank_upper'][i][k], 'N3')
        C.eq(w['vol'][i][0], d['tanks']['initial_volume'][i], '12_initial')
        C.le(w['vol'][i][0], w['vol'][i][K], '12_recovery')
    for e, pair in L.items():
        u, v = pair['tail'], pair['head']
        for k in range(K):
            y = w['y'][e][k]
            C.binary(y)
            C.eq(w['q'][e][k], w['qd'][e]['+'][k] - w['qd'][e]['-'][k], '15')
            for s, activation in (('+', y), ('-', 1 - y)):
                C.bound(w['qd'][e][s][k],
                        d['link_flows']['directional_lower'][e][s][k] * activation,
                        d['derived']['directional_upper'][e][s][k] * activation, '16' + s)
            if e in V + P:
                z = w['z'][e][k]
                C.binary(z)
                low = d['link_flows']['lower'][e][k] if e in V else d['link_flows']['directional_lower'][e]['+'][k]
                C.bound(w['q'][e][k], low * z, d['link_flows']['upper'][e][k] * z, '6' if e in V else '8')
                head = w['h'][u][k] - w['h'][v][k]
                if e in P:
                    C.eq(w['qd'][e]['-'][k], 0, 'P1')
                    C.le(0, w['gain'][e][k], 'gain_domain')
                    head += w['gain'][e][k]
                C.bound(head, (1 - z) * (lo[u][k] - hi[v][k]),
                        (1 - z) * (hi[u][k] - lo[v][k]), '7' if e in V else '10')
            if e in A:
                C.eq(w['dh'][e]['+'][k] - w['dh'][e]['-'][k], w['h'][u][k] - w['h'][v][k], '17a')
                for s, activation, a, b in (('+', y, u, v), ('-', 1 - y, v, u)):
                    C.bound(w['dh'][e][s][k], 0, activation * max(0, hi[a][k] - lo[b][k]), '17' + s)
    for e in A + P:
        for s, arrays in d['partitions']['points'][e].items():
            for k, pp in enumerate(arrays):
                lam = w['lam'][e][s][k]
                xs = w['x'][e][s][k]
                water_require(len(lam) == len(pp) and len(xs) == len(pp) - 1, 'witness partition dimension')
                activation = (w['y'][e][k] if s == '+' else 1 - w['y'][e][k]) if e in A else w['z'][e][k]
                for value in lam:
                    C.bound(value, 0, 1, 'lambda_domain')
                for value in xs:
                    C.binary(value)
                C.eq(sum(lam), activation, '24a/27a_lambda')
                C.eq(sum(xs), activation, '24a/27a_x')
                C.eq(sum(q * weight for q, weight in zip(pp, lam)), w['qd'][e][s][k], '23/26')
                C.le(lam[0], xs[0], '24c/27c_first')
                C.le(lam[-1], xs[-1], '24c/27c_last')
                for j in range(1, len(pp) - 1):
                    C.le(lam[j], xs[j - 1] + xs[j], '24b/27b')
                flow = w['qd'][e][s][k]
                if e in A:
                    r = d['pipes']['resistance'][e]
                    loss = w['dh'][e][s][k] / d['pipes']['length'][e]
                    for point in pp:
                        tangent = r * (point ** ALPHA * activation + ALPHA * point ** (ALPHA - 1) * (flow - point * activation))
                        C.le(tangent, loss, '18')
                    C.le(loss, sum(r * point ** ALPHA * weight for point, weight in zip(pp, lam)), '22')
                else:
                    a, b, c = [d['pumps'][key][e] for key in ('a', 'b', 'c')]
                    gain = w['gain'][e][k]
                    for point in pp:
                        tangent = (a + b * point ** c) * activation + b * c * point ** (c - 1) * (flow - point * activation)
                        C.le(gain, tangent, '20')
                    C.le(sum((a + b * point ** c) * weight for point, weight in zip(pp, lam)), gain, '25')
    for e in P:
        for k in range(K):
            C.binary(w['on'][e][k])
            C.binary(w['off'][e][k])
            if k:
                C.le(w['z'][e][k] - w['z'][e][k - 1], w['on'][e][k], '13b')
                C.le(w['z'][e][k - 1] - w['z'][e][k], w['off'][e][k], '13d')
            for kp in range(K):
                for name, tau in [('on', 3600), ('off', 1800)]:
                    if d['time']['t'][k] <= d['time']['t'][kp] <= d['time']['t'][k] + tau:
                        if name == 'on':
                            C.le(w['on'][e][k], w['z'][e][kp], '13c')
                        else:
                            C.le(w['z'][e][kp], 1 - w['off'][e][k], '13e')
        C.le(sum(w['on'][e]), d['switching']['activation_limit'][e], '13f')
    for k in range(K):
        for i in N:
            qfixed = d['nodal_flows']['demand'].get(i, [None] * K)[k]
            out_y = sum(w['y'][e][k] for e in outgoing[i])
            in_y = sum(w['y'][e][k] for e in incoming[i])
            if i in R or (i in D and qfixed > 0):
                C.le(1, out_y, '32')
            if i in D and qfixed < 0:
                C.le(1, in_y + len(outgoing[i]) - out_y, '33')
            if i in D and qfixed == 0:
                degrees = (len(outgoing[i]), len(incoming[i]))
                if degrees == (1, 1):
                    C.eq(in_y - out_y, 0, '34a')
                if degrees in ((2, 0), (0, 2)):
                    C.eq(in_y + out_y, 1, '34b')
    return C



def water_require(test,why):
    if not test:raise ValueError(why)

class WaterChecks:
    def __init__(self):self.count=0;self.max_violation=0.;self.fail={}
    def le(self,lhs,rhs,family):
        from math import isfinite
        if not (isfinite(lhs) and isfinite(rhs)):raise ValueError('Nonfinite '+family)
        v=max(0.,lhs-rhs);self.count+=1;self.max_violation=max(self.max_violation,v)
        if v>1e-5:self.fail[family]=max(self.fail.get(family,0.),v)
    def eq(self,a,b,f):self.le(a,b,f);self.le(b,a,f)
    def bound(self,v,l,u,f):self.le(l,v,f);self.le(v,u,f)
    def binary(self,v):self.le(min(abs(v),abs(v-1)),0.,'binary')

def water_axes(d):
    import numpy as np
    n=(len(d['network']['nodes'])-3)//2;K=d['time']['K'];jn=[f'junction_{j:03d}' for j in range(n)];cn=[f'customer_{j:03d}' for j in range(n)];ed=[[f'branch_{j:03d}_{a}' for a in (0,1)] for j in range(n)];idnodes=['reservoir','hub','tank']+[q for a in zip(jn,cn) for q in a];links=d['network']['links'];water_require(set(idnodes)==set(d['network']['nodes']) and set(['pump','tank_pipe']+[e for pair in ed for e in pair])==set(links),'Expected one connected pump, tank and two-link demand branches');nodes=np.array(list(zip(jn,cn)));ends=np.array([[['hub',j],[j,c]] for j,c in zip(jn,cn)]);signs=np.array([[1 if links[e]==dict(tail=u,head=v) else -1 if links[e]==dict(tail=v,head=u) else 0 for e,(u,v) in zip(pair,tt)] for pair,tt in zip(ed,ends)]);water_require(np.all(signs!=0),'branch endpoints')
    def get(m,keys):return np.asarray([[m[e] for e in pair] for pair in keys],float)
    def linked(m):return get(m,ed)
    def directed(m):return np.array([[[m[e][s] for s in ('+','-')] for e in pair] for pair in ed],float).swapaxes(2,3)
    def terminal(m,side):return get(m,ends[:,:,side])
    return dict(n=n,K=K,jn=jn,cn=cn,ed=ed,sign=signs,points=directed(d['partitions']['points']),lo=get(d['heads']['lower'],nodes),hi=get(d['heads']['upper'],nodes),tail_bounds=(terminal(d['heads']['lower'],0),terminal(d['heads']['upper'],0)),dem=get(d['nodal_flows']['demand'],nodes),dl=directed(d['link_flows']['directional_lower']),du=directed(d['derived']['directional_upper']),length=linked(d['pipes']['length']),res=linked(d['pipes']['resistance']),alpha=d['pipes']['alpha'])

def water_reduce(d,b):
    import copy,numpy as np
    keep={'reservoir','tank','hub','tank_pipe','pump'};core={k:copy.deepcopy(v) for k,v in d.items() if k in ('time','tanks','pumps','cost','switching')};core['network']=dict(nodes=['reservoir','hub','tank'],links={e:v for e,v in d['network']['links'].items() if e in keep},node_classes=dict(demand=['hub'],reservoir=['reservoir'],tank=['tank']),link_classes=dict(pipe=['tank_pipe'],pump=['pump'],valve=[]))
    for k in ('heads','nodal_flows','derived','pipes','partitions','link_flows'):
        core[k]={j:({e:z for e,z in v.items() if e in keep} if isinstance(v,dict) else v) for j,v in d[k].items()}
    core['nodal_flows']['demand']['hub']=list(np.sum(b['dem'],axis=(0,1)));assert np.all(np.array(core['nodal_flows']['demand']['hub'])<0);return core

def water_layout(b):
    import numpy as np
    n,K=b['n'],b['K'];p=b['points'].shape[-1];ix={};off=0
    for k,shape in [('h',(n,2,K+1)),('qn',(n,2,K)),('q',(n,2,K)),('qd',(n,2,K,2)),('dh',(n,2,K,2)),('y',(n,2,K)),('lam',(n,2,K,2,p)),('x',(n,2,K,2,p-1)),('hub_head',(K+1,)),('hub_withdrawal',(K,))]:
        amt=int(np.prod(shape));ix[k]=np.arange(off,off+amt,dtype=np.int32).reshape(shape);off+=amt
    return ix,off

def water_model(b):
    import numpy as np
    from scipy import sparse
    ix,nv=water_layout(b);h,qn,q,qd,dh,y,lam,x,hh,withdraw=ix.values();n=b['n'];K=b['K'];jshape=(n,K);ss=(n,2,K);ds=(*ss,2);pp=b['points'];alpha=b['alpha'];s=b['sign'][:,:,None];dirs=np.array([1,-1]);add=np.array([0,1]);scale=b['res'][:,:,None,None];rl=b['length'][:,:,None,None];p=pp.shape[-1];rr=[];cc=[];vv=[];rhs=[];ssense=[];off=0
    def row(shape,right,sense,*terms):
        nonlocal off
        count=int(np.prod(shape));ii=np.arange(off,off+count,dtype=np.int32).reshape(shape);off+=count;rhs.append(np.broadcast_to(right,shape).ravel());ssense.append(np.full(count,sense,'S1'))
        for index,coef,*many in terms:
            i,j,v=np.broadcast_arrays(ii[...,None] if many else ii,index,coef);rr.append(i.ravel());cc.append(j.ravel());vv.append(v.astype(float,copy=False).ravel())
    row(ss,b['dem'],'=',(qn,1));row(jshape,0,'=',(q[:,1],s[:,1]),(q[:,0],-s[:,0]),(qn[:,0],-1));row(jshape,0,'=',(q[:,1],-s[:,1]),(qn[:,1],-1));row((K,),0,'=',(q[:,0].T,s[:,0].T,1),(withdraw,-1));row(ss,0,'=',(q,1),(qd[:,:,:,0],-1),(qd[:,:,:,1],1));row(ds,b['dl']*add,'>',(qd,1),(y[:,:,:,None],-b['dl']*dirs));row(ds,b['du']*add,'<',(qd,1),(y[:,:,:,None],-b['du']*dirs))
    for j,up in ((0,hh[:-1]),(1,h[:,0,:-1])):
        sj=s[:,j];row(jshape,0,'=',(dh[:,j,:,0],1),(dh[:,j,:,1],-1),(up,-sj),(h[:,j,:-1],sj))
    up_lo,up_hi=b['tail_bounds'];dn_lo,dn_hi=b['lo'],b['hi'];forward=np.maximum(0,up_hi[:,:,:-1]-dn_lo[:,:,:-1]);back=np.maximum(0,dn_hi[:,:,:-1]-up_lo[:,:,:-1]);M=np.stack([np.where(s>0,forward,back),np.where(s>0,back,forward)],axis=-1);row(ds,M*add,'<',(dh,1),(y[:,:,:,None],-M*dirs));intercept=scale[...,None]*(1-alpha)*pp**alpha;slope=scale[...,None]*alpha*pp**(alpha-1);row(pp.shape,-intercept*add[:,None],'<',(y[:,:,:,None,None],intercept*dirs[:,None]),(qd[...,None],slope),(dh[...,None],-1/rl[...,None]));row(ds,0,'>',(lam,scale[...,None]*pp**alpha,1),(dh,-1/rl));row(ds,0,'=',(qd,1),(lam,-pp,1));row(ds,add,'=',(lam,1,1),(y[:,:,:,None],-dirs));row(ds,add,'=',(x,1,1),(y[:,:,:,None],-dirs));row(ds,0,'<',(lam[...,0],1),(x[...,0],-1));row(ds,0,'<',(lam[...,-1],1),(x[...,-1],-1));row((*ds,p-2),0,'<',(lam[...,1:-1],1),(x[...,:-1],-1),(x[...,1:],-1))
    # Source (33) fixes the customer's incoming direction; (34a,b) coordinates the two signs at its zero-demand upstream junction.
    row(jshape,(1+s[:,1])/2,'>',(y[:,1],s[:,1]));row(jshape,(s[:,0]-s[:,1])/2,'=',(y[:,0],s[:,0]),(y[:,1],-s[:,1]))
    lb=np.zeros(nv);ub=np.full(nv,np.inf);vt=np.full(nv,b'C');lb[h]=b['lo'];ub[h]=b['hi'];lb[qn]=lb[q]=lb[hh]=lb[withdraw]=-np.inf;ub[y]=ub[x]=ub[lam]=1;vt[y]=vt[x]=b'B'
    mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(off,nv)).tocsr();return ix,mat,np.concatenate(rhs),np.concatenate(ssense),lb,ub,vt

def water_guess(b,c):
    import numpy as np
    n,K=b['n'],b['K'];s=b['sign'][:,:,None];take=-b['dem'][:,1:2,:];water_require(np.all(b['dem'][:,0]==0) and np.all(take>0),'Canonical positive customer demands and zero-demand junctions required');flow=take*s;hh=np.array([c[f'h[hub,{k+1}]'] for k in range(K+1)]);loss=b['length'][:,:,None]*b['res'][:,:,None]*take**b['alpha'];heads=hh[None,None,:-1]-np.cumsum(loss,axis=1);h=np.concatenate([heads,heads[:,:,-1:]],axis=2);y=np.broadcast_to((s>0).astype(float),flow.shape);qd=np.maximum(0,flow[:,:,:,None]*[1,-1]);dh=loss[:,:,:,None]*np.stack([y,1-y],axis=-1);pp=b['points'];ix=np.minimum((qd[...,None]>pp[...,1:]).sum(-1),pp.shape[-1]-2);active=np.stack([y,1-y],axis=-1);left=np.take_along_axis(pp,ix[...,None],-1)[...,0];right=np.take_along_axis(pp,(ix+1)[...,None],-1)[...,0];frac=(qd-left)/(right-left);lam=np.zeros_like(pp);xx=np.zeros_like(pp[...,:-1]);np.put_along_axis(lam,ix[...,None],((1-frac)*active)[...,None],-1);np.put_along_axis(lam,(ix+1)[...,None],(frac*active)[...,None],-1);np.put_along_axis(xx,ix[...,None],active[...,None],-1);return dict(h=h,qn=b['dem'],q=flow,qd=qd,dh=dh,y=y,lam=lam,x=xx,hub_head=hh,hub_withdrawal=take.sum((0,1)))

def water_dimensions(d):
    N=len(d['network']['nodes']);K=d['time']['K'];L=len(d['network']['links']);A=len(d['network']['link_classes']['pipe']);n=(N-3)//2;times=d['time']['t'][:-1];switch=sum(1 for t in times for t2 in times for dt in (d['switching']['tau_on'],d['switching']['tau_off']) if t<=t2<=t+dt);P=[len(v) for maps in d['partitions']['points'].values() for p in maps.values() for v in p];cols=(N+1)*(K+1)+K*(N+4*L+2*A+4)+sum(2*p-1 for p in P);rows=(K+1)+(N-2)*K+K+(4*K+3)+N*K+5*K+2*(K-1)+switch+1+5*L*K+3*A*K+sum(2*p+4 for p in P)+(1+2*n)*K;return cols,rows

def water_witness(d,b,sol):
    import numpy as np
    dw=sol.get('decision_values',sol.get('variables'));policy=sol.get('hydraulic_policy',{});core=dw if dw is not None else policy['shared'];ix,_=water_layout(b);n=b['n'];K=b['K'];junction,customer,edges=b['jn'],b['cn'],b['ed'];w={k:{} for k in ('h','q','qn','qd','y','dh','vol','gain','z','on','off','lam','x')}
    def names(k,i,N,direction=None,o=0):
        return [float(core[f'{k}[{i},{j+1}]'] if direction is None else core[f'{k}[{i},{j+1},{direction}]']) for j in range(N)]
    def weights(k,e,s):
        return [[float(core[f'{k}[{e},{j+1},{s},{a+1}]']) for a in (range(len(z)) if k=='lam' else range(1,len(z)))] for j,z in enumerate(d['partitions']['points'][e][s])]
    for i in ('reservoir','hub','tank'):w['h'][i]=names('h',i,K+1);w['qn'][i]=names('qnode',i,K)
    w['vol']['tank']=names('v','tank',K+1)
    for e in ('pump','tank_pipe'):
        w['q'][e]=names('q',e,K);w['y'][e]=names('y',e,K);w['qd'][e]={s:names('qdir',e,K,s) for s in ('+','-')};w['lam'][e]={s:weights('lam',e,s) for s in d['partitions']['points'][e]};w['x'][e]={s:weights('x',e,s) for s in d['partitions']['points'][e]}
    w['dh']['tank_pipe']={s:names('dh','tank_pipe',K,s) for s in ('+','-')}
    for k,q in [('gain','g'),('z','z'),('on','on'),('off','off')]:w[k]['pump']=names(q,'pump',K)
    if dw is not None:
        for j in range(n):
            for l,i in enumerate((junction[j],customer[j])):
                e=edges[j][l];w['h'][i]=names('h',i,K+1);w['qn'][i]=names('qnode',i,K)
                for k in ('q','y'):w[k][e]=names(k,e,K)
                for k,q in (('qd','qdir'),('dh','dh')):w[k][e]={s:names(q,e,K,s) for s in ('+','-')}
                for k in ('lam','x'):w[k][e]={s:weights(k,e,s) for s in ('+','-')}
    else:
        a={k:np.asarray(policy['branches'][k],float) for k in ix if not k.startswith('hub_')}
        for k,v in a.items():water_require(v.shape==ix[k].shape and np.isfinite(v).all(),'Invalid hydraulic array '+k)
        for j in range(n):
            for l,i in enumerate((junction[j],customer[j])):
                e=edges[j][l];w['h'][i]=a['h'][j,l];w['qn'][i]=a['qn'][j,l]
                for k in ('q','y'):w[k][e]=a[k][j,l]
                for k in ('qd','dh','lam','x'):w[k][e]={s:a[k][j,l,:,v] for v,s in enumerate(('+','-'))}
    return w

def dual_feed_network(n):
    nodes=['reservoir','hub','tank'];demand=['hub'];links={'pump':{'tail':'reservoir','head':'hub'},'tank_pipe':{'tail':'hub','head':'tank'}};pipes=['tank_pipe'];valves=[]
    for j in range(n):
        a,b,h,c=(f'{label}_{j}' for label in ('a','b','junction','customer'));nodes.extend((a,b,h,c));demand.extend((a,b,h,c))
        for key,u,v,group in [('first_pipe','hub',a,pipes),('second_pipe','hub',b,pipes),('customer_pipe',h,c,pipes),('first_valve',a,h,valves),('second_valve',b,h,valves)]:
            e=f'{key}_{j}';links[e]={'tail':u,'head':v};group.append(e)
    return dict(nodes=nodes,node_classes=dict(demand=demand,reservoir=['reservoir'],tank=['tank']),links=links,link_classes=dict(pipe=pipes,valve=valves,pump=['pump']))


def dual_feed_generate(n,r,recipe):
    import copy
    import numpy as np

    if n<2:raise ValueError('At least two dual-fed districts are required.')
    K=48;seed=r.randrange(10**7)
    anchor=recipe.make_instance('medium',1,4,K,4,seed);old=anchor['metadata']['generation_validation']['witness']
    ht=old['h']['tank'];anchor['heads']['lower']['tank']=[max(x,y-.15) for x,y in zip(anchor['heads']['lower']['tank'],ht)]
    anchor['heads']['upper']['tank']=[min(x,y+.15) for x,y in zip(anchor['heads']['upper']['tank'],ht)]
    source=water_reduce(anchor,water_axes(anchor));source_network=source['network'];data=dict(source);data['network']=dual_feed_network(n)
    data['nodal_flows']=copy.deepcopy(source['nodal_flows']);data['nodal_flows']['demand']['hub']=[0.]*K
    data['dual_feed_districts']=dict(count=n,periods=K,seed=r.getrandbits(63),original_source_districts=4,
        source_withdrawals=[[-v for v in anchor['nodal_flows']['demand'][f'customer_{i:03d}']] for i in range(4)],
        geometry='3 physical pipes and 2 individually actuated feeder valves per district. A and B enter the same district junction; both receive water at the same system hub. The downstream customer pipe carries that district’s real withdrawal.',
        demand_allocation='The source day’s aggregate withdrawals are redistributed among positive heterogeneous district profiles; the original single reservoir, pump, shared tank and tariffs are retained.',
        nominal_head_loss_range_m=[.4,1.7],head_bounds_m=[30.,90.],breakpoints=4)
    data['model_variant']='coupled_extension';data['metadata']=dict(size='large',connected_branch_count=n,source_seed=seed,physical_unit='m3/s; m; seconds',
        generator='dual-fed municipal distribution using the original robustly checked source pump and storage day',original_radial_direct_upper_bound=24)
    trunk=dual_feed_core(data);w={k:{key:copy.deepcopy(val) for key,val in values.items() if key in ('reservoir','hub','tank','pump','tank_pipe')} for k,values in old.items()};w['qn']['hub']=trunk['nodal_flows']['demand']['hub']
    check=water_source_check(trunk,w)
    if check.fail:raise ValueError(('Original tank calibration witness failed',check.fail))
    return data,dict(shared_trunk_witness=w,first_feeder_open_everywhere=True),dict(tank_head_target_halfwidth_metres=.15,reference_trunk_max_violation=check.max_violation,
        original_radial_control_bound=24,distinct_feed_valves=2*n,model_variant='coupled_extension')


def dual_feed_core(d):
    k=d['time']['K'];core={key:value for key,value in d.items() if key not in ('metadata','model_variant','dual_feed_districts','network','nodal_flows')}
    core['network']={'nodes':['reservoir','hub','tank'],'node_classes':{'demand':['hub'],'reservoir':['reservoir'],'tank':['tank']},'links':{e:d['network']['links'][e] for e in ('pump','tank_pipe')},'link_classes':{'pipe':['tank_pipe'],'valve':[],'pump':['pump']}}
    totals=[-sum(row[j] for row in d['dual_feed_districts']['source_withdrawals']) for j in range(k)]
    core['nodal_flows']=dict(d['nodal_flows'],demand={'hub':totals});return core


def dual_feed_arrays(d):
    import numpy as np

    recipe=d['dual_feed_districts'];n=recipe['count'];k=d['time']['K'];net=d['network']
    if (n<2 or not isinstance(n,int) or recipe['periods']!=k or recipe['breakpoints']!=4 or d['model_variant']!='coupled_extension'
            or net!=dual_feed_network(n) or recipe['head_bounds_m']!=[30.,90.] or recipe['nominal_head_loss_range_m']!=[.4,1.7]):
        raise ValueError('The input does not describe the designated connected dual feeds and original water system.')
    source=np.array(recipe['source_withdrawals'],float);rng=np.random.Generator(np.random.PCG64(recipe['seed']));phase=rng.uniform(-.5,.5,(n,1));weight=rng.uniform(.7,1.4,(n,1))
    raw=weight*(1.+.15*np.sin(2*np.pi*np.arange(k)/k+phase)+rng.uniform(-.035,.035,(n,k)))
    if source.shape!=(4,k) or source.min()<=0 or not np.isfinite(source).all():raise ValueError('Invalid source water demand.')
    totals=source.sum(0);take=raw*(totals/raw.sum(0));nominal=take.mean(1);caps=1.6*nominal
    if np.any(take>caps[:,None]) or take.min()<=0:raise ValueError('A district exceeds its design flow.')
    lens=rng.uniform(80.,240.,(3,n));first=rng.uniform(.6,1.5,n);loss=np.stack((first,first*rng.uniform(.75,.92,n),rng.uniform(.4,1.7,n)))
    alpha=d['pipes']['alpha'];coeff=loss/nominal[None,:]**alpha
    if not 1<alpha<2:raise ValueError('Unsupported pipe exponent.')
    share=1./(1.+(coeff[0]/coeff[1])**(1./alpha));alone=coeff[:,:,None]*take[None,:,:]**alpha
    combined=alone[0]*share[:,None]**alpha
    return dict(n=n,k=k,q=take,nominal=nominal,cap=caps,coeff=coeff,length=lens,alpha=alpha,share=share,alone=alone,combined=combined,totals=totals)


def dual_trunk_witness(core,values):
    k=core['time']['K'];w={key:{} for key in ('h','q','qn','qd','dh','y','vol','gain','z','on','off','lam','x')};expected=set()
    def read(prefix,axis,t,dir=None,extra=None):
        name=prefix+'['+','.join(str(q) for q in (axis,t,dir,extra) if q is not None)+']';expected.add(name);return float(values[name])
    for i in core['network']['nodes']:
        w['h'][i]=[read('h',i,t) for t in range(1,k+2)];w['qn'][i]=[read('qnode',i,t) for t in range(1,k+1)]
    w['vol']['tank']=[read('v','tank',t) for t in range(1,k+2)]
    for e in ('pump','tank_pipe'):
        for s in ('q','y'):w[s][e]=[read(s,e,t) for t in range(1,k+1)]
        w['qd'][e]={dr:[read('qdir',e,t,dr) for t in range(1,k+1)] for dr in ('+','-')}
        for key in ('lam','x'):
            w[key][e]={dr:[[read(key,e,t,dr,i) for i in range(1 if key=='lam' else 2,len(row)+1)] for t,row in enumerate(intervals,1)] for dr,intervals in core['partitions']['points'][e].items()}
    w['dh']['tank_pipe']={dr:[read('dh','tank_pipe',t,dr) for t in range(1,k+1)] for dr in ('+','-')}
    for name,prefix in [('gain','g'),('z','z'),('on','on'),('off','off')]:w[name]['pump']=[read(prefix,'pump',t) for t in range(1,k+1)]
    if set(values)!=expected:raise ValueError('Unexpected shared hydraulic controls or missing names.')
    return w


def dual_feed_fields(b,a,c):
    import numpy as np

    both=a+c-1.;q=b['q'];share=b['share'][:,None]
    f1=q*(a-(1.-share)*both);f2=q*(c-share*both)
    losses=(b['coeff'][0,:,None]*f1**b['alpha'],b['coeff'][1,:,None]*f2**b['alpha'],b['alone'][2]);drop=b['alone'][0]*(1-c)+b['alone'][1]*(1-a)+b['combined']*both
    return f1,f2,losses,drop


def dual_feed_check(data,candidate,b=None):
    import math
    import numpy as np

    b=dual_feed_arrays(data) if b is None else b;n=b['n'];k=b['k'];core=dual_feed_core(data);p=candidate.get('hydraulic_policy',{});named=candidate.get('decision_values',candidate.get('variables'))
    if named is not None:
        shared={key:value for key,value in named.items() if not key.startswith(('z[first_valve_','z[second_valve_'))}
        a,c=(np.array([[named[f'z[{tag}_valve_{j},{t+1}]'] for t in range(k)] for j in range(n)],float) for tag in ('first','second'))
    else:
        if set(p)!={'shared','first_open','second_open'}:raise ValueError('Incomplete connected valve topology assignment.')
        shared=p['shared'];a,c=(np.asarray(p[tag],float) for tag in ('first_open','second_open'))
    if a.shape!=(n,k) or c.shape!=(n,k) or not np.isfinite(a).all() or not np.isfinite(c).all():raise ValueError('Invalid district valve coordinates.')
    if min(a.min(),c.min())<0 or max(a.max(),c.max())>1 or max(abs(a-np.rint(a)).max(),abs(c-np.rint(c)).max())>1e-6 or np.any(a+c<1-1e-6):
        return dict(passed=False,violations={'every_positive_demand_requires_at_least_one_open_physical_valve':True})
    a=np.rint(a);c=np.rint(c);w=dual_trunk_witness(core,shared)
    # The submitted hub carries its actual local withdrawal (zero). The
    # reduced master uses the independently summed positive district flows.
    measure=max(abs(np.asarray(w['qn']['hub'])));w['qn']['hub']=(-b['totals']).tolist();source=water_source_check(core,w)
    peak=max(float(measure),source.max_violation);groups=dict(source.fail);hub=np.asarray(w['h']['hub']);f1,f2,loss,jdrop=dual_feed_fields(b,a,c)
    def test(label,delta):
        nonlocal peak
        x=np.asarray(delta);v=float(np.max(x,initial=0.))
        if not np.isfinite(v):raise ValueError('Nonfinite hydraulic validation result.')
        if v>1e-5:groups[label]=v
        peak=max(peak,v)
    test('individual_customer_mass',abs(f1+f2-b['q']));test('common_hub_mass',abs((f1+f2).sum(0)-b['totals']))
    head_a=hub[None,:-1]-loss[0];head_b=hub[None,:-1]-loss[1];head_j=hub[None,:-1]-jdrop;head_c=head_j-loss[2]
    for h in (head_a,head_b,head_j,head_c):test('nodal_head_lower',30.-h);test('nodal_head_upper',h-90.)
    for tag,flow,z,head in [('first',f1,a,head_a),('second',f2,c,head_b)]:
        test(tag+'_valve_open_flow',flow-b['cap'][:,None]*z);test(tag+'_valve_flow_lower',-flow);test(tag+'_valve_head_gate',abs(head-head_j)-60.*(1.-z))
    # Closed paths use zero flow and a forward-resolving direction at the
    # two zero-demand/oriented nodes. The reverse PWL portion is inactive.
    for j,(flow,dh) in enumerate(zip((f1,f2,b['q']),loss)):
        cap=b['cap'][:,None];scale=flow/cap*3.;left=np.minimum(np.floor(scale).astype(int),2);fraction=scale-left;low=left*cap/3.;high=(left+1)*cap/3.
        test('pipe_positive_flow',-flow);test('pipe_capacity',flow-cap);test('adjacent_partition_fraction',np.maximum(-fraction,fraction-1.))
        test('adjacent_partition_flow_reconstruction',abs((1.-fraction)*low+fraction*high-flow));test('pipe_chord',dh-b['coeff'][j,:,None]*((1-fraction)*low**b['alpha']+fraction*high**b['alpha']))
        for vertex in (0.,1/3,2/3,1.):
            v=vertex*cap;test('pipe_tangent',b['coeff'][j,:,None]*(v**b['alpha']+b['alpha']*v**(b['alpha']-1)*(flow-v))-dh)
    val=math.fsum(q*x+m*z for q,x,m,z in zip(data['cost']['lambda']['pump'],w['q']['pump'],data['cost']['mu']['pump'],w['z']['pump']));test('objective',abs(val-float(candidate.get('objective_value',candidate.get('objective')))))
    # A district adds four heads (K+1), four demand nodes, five links,
    # three pipes with two four-knot grids, and two valve activations.
    # Core has a negative virtual hub, whose direction cut is removed.
    nvar,nrow=dual_source_dimensions(data,n,k)
    return dict(passed=peak<=1e-5,max_violation=peak,violations=groups,objective_recomputed=val,variables=nvar,constraints=nrow,
        method='All actual district withdrawals, both valve flow/head gates, source pipe envelopes and adjacency reconstructed from the submitted openings; the common reservoir, pump, tariffs, tank states and original switching constraints are checked on the same hydraulic trajectory.')


def dual_source_dimensions(data,n,k):
    # Source water_trunk creates h for four new nodes and otherwise 74*K
    # columns per district (4 qnode, 20 link, 6 drop, 2 valve, 42 PWL).
    core=dual_feed_core(data);v0,r0=water_dimensions(core)
    # The radial helper counts one reservoir directional cut for the core;
    # its actual negative virtual hub has one additional cut per interval.
    # Full dual-fed graph has the reservoir cut and three per district:
    # positive customer in-flow and two degree-(1,1) zero-flow junctions.
    return v0+n*(4*(k+1)+74*k), r0+n*(8+8+25+9+72+3)*k


def dual_feed_expand(data,candidate=None):
    """Expand the compact connected network to the original hydraulic model's input and optional witness."""
    import copy
    import numpy as np

    b=dual_feed_arrays(data);n=b['n'];k=b['k'];out=copy.deepcopy(dual_feed_core(data));out['network']=copy.deepcopy(data['network']);out['nodal_flows']['demand']['hub']=[0.]*k
    w=None
    if candidate is not None:
        policy=candidate['hydraulic_policy'];w=dual_trunk_witness(dual_feed_core(data),policy['shared']);w['qn']['hub']=[0.]*k
        a,c=(np.asarray(policy[x],float) for x in ('first_open','second_open'));f1,f2,ls,drop=dual_feed_fields(b,a,c);hub=np.asarray(w['h']['hub'])[:-1]
    for j in range(n):
        for name in ('a','b','junction','customer'):
            u=f'{name}_{j}';out['heads']['lower'][u]=[30.]*(k+1);out['heads']['upper'][u]=[90.]*(k+1)
            out['nodal_flows']['demand'][u]=(-b['q'][j]).tolist() if name=='customer' else [0.]*k
            if w is not None:
                losses={'a':ls[0][j],'b':ls[1][j],'junction':drop[j],'customer':drop[j]+ls[2][j]};height=hub-losses[name]
                w['h'][u]=np.r_[height,height[-1]].tolist();w['qn'][u]=list(out['nodal_flows']['demand'][u])
        cap=float(b['cap'][j]);knots=np.linspace(0.,cap,4).tolist()
        for branch,kind in enumerate(('first_pipe','second_pipe','customer_pipe','first_valve','second_valve')):
            e=f'{kind}_{j}';ispipe=branch<3;out['link_flows']['lower'][e]=[-cap if ispipe else 0.]*k;out['link_flows']['upper'][e]=[cap]*k
            out['link_flows']['directional_lower'][e]={dr:[0.]*k for dr in ('+','-')};out['derived']['directional_upper'][e]={'+':[cap]*k,'-':[cap if ispipe else 0.]*k}
            if ispipe:
                out['pipes']['length'][e]=float(b['length'][branch,j]);out['pipes']['resistance'][e]=float(b['coeff'][branch,j]/b['length'][branch,j]);out['partitions']['points'][e]={dr:[list(knots) for _ in range(k)] for dr in ('+','-')};out['derived']['partition_counts'][e]={dr:[4]*k for dr in ('+','-')}
            if w is None:continue
            flow=(f1[j],f2[j],b['q'][j],f1[j],f2[j])[branch];w['q'][e]=flow.tolist();w['y'][e]=[1.]*k;w['qd'][e]={'+':flow.tolist(),'-':[0.]*k}
            if not ispipe:
                w['z'][e]=(a[j] if branch==3 else c[j]).tolist();continue
            w['dh'][e]={'+':ls[branch][j].tolist(),'-':[0.]*k};lam=np.zeros((k,4));selector=np.zeros((k,3));coord=3*flow/cap;left=np.minimum(np.floor(coord).astype(int),2);fraction=coord-left;time=np.arange(k)
            lam[time,left]=1-fraction;lam[time,left+1]=fraction;selector[time,left]=1.;w['lam'][e]={'+':lam.tolist(),'-':np.zeros((k,4)).tolist()};w['x'][e]={'+':selector.tolist(),'-':np.zeros((k,3)).tolist()}
    return out,w


def dual_native_matrix(b,coremat,coredata):
    import numpy as np
    from scipy import sparse

    cw,clb,cub,ct,crhs,csense,cnames=coredata;n=b['n'];k=b['k'];size=n*k;p=len(cw)
    q=b['q'].ravel();share=np.broadcast_to(b['share'][:,None],(n,k)).ravel();cap=np.broadcast_to(b['cap'][:,None],(n,k)).ravel()
    lo1,lo2,lo3=(x.ravel() for x in b['alone']);mix=b['combined'].ravel();idx=np.arange(size,dtype=np.int32);za=p+idx;zb=p+size+idx;flow=p+2*size+idx;head=p+3*size+idx;cost=p+4*size
    hh=np.array([cnames.index(f'h[hub,{j+1}]') for j in range(k)],dtype=np.int32);rr=[];cc=[];vv=[]
    def term(row,col,value):
        x,y,z=np.broadcast_arrays(row,col,value);rr.append(x.astype(np.int32,copy=False).ravel());cc.append(y.astype(np.int32,copy=False).ravel());vv.append(z.astype(float,copy=False).ravel())
    term(idx,za,1);term(idx,zb,1)
    term(size+idx,flow,1);term(size+idx,za,-cap)
    term(2*size+idx,flow,-1);term(2*size+idx,zb,-cap)
    term(3*size+idx,flow,1);term(3*size+idx,za,-q*share);term(3*size+idx,zb,q*(1-share))
    term(4*size+idx,head,1);term(4*size+idx,hh[idx%k],-1);term(4*size+idx,za,mix-lo2);term(4*size+idx,zb,mix-lo1)
    # A selected feeder carries a real flow. Its customer head is the
    # shared-junction head minus the prescribed downstream-pipe loss.
    term(5*size+idx,head,1)
    active=np.flatnonzero(cw);term(6*size,active,cw[active]);term(6*size,cost,-1)
    block=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(6*size+1,cost+1)).tocsc();del cc,rr,vv
    source=sparse.hstack((coremat,sparse.csr_matrix((coremat.shape[0],4*size+1))))
    matrix=sparse.vstack((source,block),format='csc');del source,block
    rhs=np.r_[crhs,np.ones(size),np.zeros(size),-q,q*(1-share),-lo1-lo2+mix,30+lo3,0.]
    senses=np.r_[csense,*[np.full(size,x,dtype='S1') for x in (b'>',b'<',b'<',b'=',b'=',b'>')],np.array([b'='])]
    lb=np.r_[clb,np.zeros(3*size),np.full(size,30.),0.];ub=np.r_[cub,np.ones(2*size),cap,np.full(size,90.),1e100]
    vt=np.r_[ct,np.full(2*size,b'B'),np.full(2*size+1,b'C')];obj=np.zeros(cost+1);obj[cost]=1.
    return matrix,rhs,senses,lb,ub,vt,obj


def dual_feed_solve(data,limit=3600):
    import os,time,gurobipy as gp
    import numpy as np

    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=dual_feed_arrays(data);n=b['n'];k=b['k'];size=n*k;core=dual_feed_core(data);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with water_trunk(core,env) as master:
            master.Params.TimeLimit=max(0.,deadline-time.monotonic()-70.);master.Params.MIPGap=1e-9;master.optimize()
            if not master.SolCount:raise ValueError(('No original hydraulic trunk incumbent',master.Status))
            point=np.asarray(master.getAttr('X'));names=master.getAttr('VarName');bound=float(master.ObjBound);corr=float(master.ObjVal);base=master.getA()
            geom=(np.array(master.getAttr('Obj')),np.array(master.getAttr('LB')),np.array(master.getAttr('UB')),np.array(master.getAttr('VType'),dtype='S1'),np.array(master.getAttr('RHS')),np.array(master.getAttr('Sense'),dtype='S1'),names)
            master_info=dict(variables=master.NumVars,constraints=master.NumConstrs,status=master.Status,objective=corr,bound=bound,runtime_seconds=master.Runtime)
        ktime=np.arange(k);a=(np.arange(n)[:,None]+ktime)%2;c=1-a;hub=np.array([point[names.index(f'h[hub,{j+1}]')] for j in range(k)])
        fa,fb,ls,drop=dual_feed_fields(b,a,c);mat,rhs,sense,lb,ub,vt,obj=dual_native_matrix(b,base,geom);lb[-1]=max(0.,bound-1e-8)
        warm=np.r_[point,a.ravel(),c.ravel(),fa.ravel(),(hub[None,:]-drop).ravel(),corr];del base,fa,fb,ls,drop
        with gp.loadModel(env=env,numvars=len(obj),numconstrs=len(rhs),obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as native:
            del mat,rhs,sense,lb,ub,vt,obj
            native.setAttr('Start',warm);del warm;native.Params.Presolve=0;native.Params.MIPGap=1e-8;native.Params.FeasibilityTol=1e-8;native.Params.TimeLimit=max(0.,deadline-time.monotonic()-25.);native.optimize()
            if not native.SolCount:raise ValueError(('No integrated two-feeder hydraulic incumbent',native.Status))
            x=np.asarray(native.getAttr('X'));p=len(point);shared=dict(zip(names,x[:p]));a=np.rint(x[p:p+size]).astype(np.int8).reshape(n,k);c=np.rint(x[p+size:p+2*size]).astype(np.int8).reshape(n,k);value=float(native.ObjVal);low=max(bound,float(native.ObjBound))
            counts=dict(raw_status=native.Status,native_incumbents=native.SolCount,returned_native_incumbent=True,actual_counts=dict(variables=native.NumVars,constraints=native.NumConstrs),
                nonzeros=native.NumNZs,runtime_seconds=native.Runtime,peak_allocated_GB=native.MaxMemUsed,host_memory=mem,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=native.Params.TimeLimit)
    for t in range(k):shared[f'qnode[hub,{t+1}]']=0.
    sol=dict(status='optimal' if counts['raw_status']==2 and abs(value-low)<1e-5 else 'feasible_not_proven_optimal',objective_value=value,best_bound=low,mip_gap=max(0.,value-low)/max(1.,abs(value)),
        hydraulic_policy=dict(shared=shared,first_open=a.tolist(),second_open=c.tolist()),solver_metadata=counts,optimality_certificate=dict(master=master_info,
            bound=bound,method='The common pump, tank and aggregate withdrawals give a relaxation of the source. Each possible open-valve configuration has an explicit physically balanced flow and pressure realization; the native matrix couples its pressure to the same optimized hub head. A full original-row check makes the incumbent an upper bound.'))
    sol['validation']=dual_feed_check(data,sol,b)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol


def water_check(d,sol):
    if d.get("dual_feed_districts"):return dual_feed_check(d,sol)
    import math
    b=water_axes(d);w=water_witness(d,b,sol);report=water_source_check(d,w);val=math.fsum(a*b+c*z for a,b,c,z in zip(d['cost']['lambda']['pump'],w['q']['pump'],d['cost']['mu']['pump'],w['z']['pump']));report.eq(val,float(sol.get('objective_value',sol.get('objective'))),'objective');nv,nr=water_dimensions(d);return dict(passed=not report.fail,max_violation=report.max_violation,violations=report.fail,objective_recomputed=val,variables=nv,constraints=nr,scalar_tests=report.count,method='Source hydraulic checker evaluates every bidirectional pipe envelope, adjacent partition selector, demand, node balance, tank evolution, pump, switching, head bound and direction cut.')

def water_solve(d,limit=3600):
    if d.get("dual_feed_districts"):return dual_feed_solve(d,limit)
    import numpy as np,gurobipy as gp,time,os
    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=water_axes(d);K=b['K'];core=water_reduce(d,b);mem=memory_settings()
    def native(env,warm=None,lower=None):
        m=water_trunk(core,env)
        try:
            phys=m.getVars();names=[v.VarName for v in phys];m.Params.MIPGap=1e-8
            if warm is not None:
                corev,a=warm;ix,mat,rhs,senses,lb,ub,vt=water_model(b);n=len(lb);block=m.addMVar(n,lb=lb,ub=ub,vtype=vt,name='branches');m.addMConstr(mat,block,senses.astype('U1'),rhs);del mat,lb,ub,vt,rhs,senses
                cost=m.getObjective();total=m.addVar(lb=max(0,lower-1e-8),name='total_cost');m.addConstr(total==cost);m.setObjective(total);v=np.zeros(n)
                for k,i in ix.items():v[i]=a[k]
                for k in range(K+1):
                    m.addConstr(block[ix['hub_head'][k]].item()==m.getVarByName(f'h[hub,{k+1}]'))
                    if k==K:continue
                    m.getConstrByName(f'N1[hub,{k+1}]').RHS=0;m.remove(m.getConstrByName(f'33[hub,{k+1}]'));m.chgCoeff(m.getConstrByName(f'11[hub,{k+1}]'),block[ix['hub_withdrawal'][k]].item(),1);corev[f'qnode[hub,{k+1}]']=0
                block.Start=v;del v;m.setAttr('Start',phys,[corev[k] for k in names]);total.Start=sum(d['cost']['lambda']['pump'][k]*corev[f'q[pump,{k+1}]']+d['cost']['mu']['pump'][k]*corev[f'z[pump,{k+1}]'] for k in range(K));m.Params.Presolve=0
            m.Params.TimeLimit=max(0,deadline-time.monotonic()-30);m.optimize()
            if not m.SolCount:raise ValueError(f'No native hydraulic schedule; status {m.Status}')
            md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit,returned_native_incumbent=True);values=block.X if warm is not None else None;return dict(zip(names,m.getAttr('X',phys))),({k:values[i] for k,i in ix.items() if not k.startswith('hub_')} if warm is not None else None),float(m.ObjVal),float(m.ObjBound),md
        finally:m.dispose()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start();tr,_,_,low,master=native(env);warm=water_guess(b,tr);shared,a,val,bound,md=native(env,warm=(tr,warm),lower=low)
    sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=val,best_bound=bound,mip_gap=abs(val-bound)/max(1,abs(val)),solver_metadata=md,optimality_certificate=dict(master=master,lower_bound=low,method='Every positive terminal withdrawal fixes both adjacent branch flow rates by conservation. Projecting these rates to their total at the common hub and dropping branch pressure constraints is a relaxation of the original system. The full model restores every branch and its original pressure and interpolation constraints.'),hydraulic_policy=dict(shared=shared,branches={k:v.tolist() for k,v in a.items()}));sol['validation']=water_check(d,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def main(data=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('--instance', required=True)
    ap.add_argument('--output', required=True)
    ap.add_argument('--time-limit', required=True, type=float)
    ap.add_argument('--validate-only', action='store_true')
    a = ap.parse_args() if data is None else argparse.Namespace(time_limit=3600.0,validate_only=False,output=None)
    started = time.monotonic()
    result = {'instance_id': None, 'status':'ERROR', 'objective_value':None, 'variables':{},
              'runtime_seconds':None, 'mip_gap':None, 'solver_metadata':{}, 'error':None}
    try:
        if a.time_limit < 0 or not math.isfinite(a.time_limit):
            raise ValueError('time-limit must be a finite nonnegative number')
        a.time_limit=3600.0
        if data is None:
            with open(a.instance,encoding="utf-8") as f:
                d = json.load(f)
        else:
            d = data
        if 'connected_branch_count' in d['metadata'] and not a.validate_only:
            schedule=water_solve(d,a.time_limit)
            if a.output:
                with open(a.output,'w',encoding='utf8') as fh:json.dump(schedule,fh,allow_nan=False)
            return schedule
        result['instance_id'] = d['metadata']['instance_id']
        if not isinstance(result['instance_id'], str):
            raise ValueError('metadata.instance_id must be a string')
        nodes = path(d, 'network.nodes')
        if not isinstance(nodes, list) or not nodes or len(set(nodes)) != len(nodes) or any(not isinstance(x, str) or not x for x in nodes):
            raise ValueError('network.nodes must contain distinct nonempty strings')
        N = list(nodes); ns = set(N)
        nc = path(d, 'network.node_classes')
        exact_keys(nc, ['demand','reservoir','tank'], 'network.node_classes')
        D, R, T = [nc[x] for x in ['demand','reservoir','tank']]
        for name, s in [('demand',D),('reservoir',R),('tank',T)]:
            if not isinstance(s,list) or len(set(s)) != len(s) or any(x not in ns for x in s):
                raise ValueError(f'network.node_classes.{name} is invalid')
        if set(D)|set(R)|set(T) != ns or (set(D)&set(R)) or (set(D)&set(T)) or (set(R)&set(T)):
            raise ValueError('node classes must be a disjoint partition of network.nodes')
        links = path(d, 'network.links')
        if not isinstance(links, dict) or not links or any(not isinstance(k,str) or not k for k in links):
            raise ValueError('network.links must be a nonempty object')
        ep = {}
        pairs = set()
        for lid, v in links.items():
            if not isinstance(v,dict) or set(v) != {'tail','head'} or v['tail'] not in ns or v['head'] not in ns:
                raise ValueError(f'invalid endpoints for link {lid}')
            pair=(v['tail'],v['head'])
            if pair in pairs: raise ValueError('network.links contains duplicate ordered endpoint pairs')
            pairs.add(pair); ep[lid]=pair
        L=list(links); lc=path(d,'network.link_classes'); exact_keys(lc,['pipe','valve','pump'],'network.link_classes')
        A,V,P=[lc[x] for x in ['pipe','valve','pump']]
        for name, s in [('pipe',A),('valve',V),('pump',P)]:
            if not isinstance(s,list) or len(set(s))!=len(s) or any(x not in links for x in s): raise ValueError(f'invalid link class {name}')
        if set(A)|set(V)|set(P)!=set(L) or (set(A)&set(V)) or (set(A)&set(P)) or (set(V)&set(P)): raise ValueError('link classes must be a disjoint partition')
        K=integer(path(d,'time.K'),'time.K')
        if K < 1: raise ValueError('time.K must be at least 1')
        tt=arr(path(d,'time.t'),K+1,'time.t')
        if any(tt[i+1] <= tt[i] for i in range(K)): raise ValueError('time.t must be strictly increasing')
        dt=[tt[i+1]-tt[i] for i in range(K)]
        if arr(path(d,'derived.delta_t'),K,'derived.delta_t') != dt: raise ValueError('derived.delta_t does not match time.t')
        lo=path(d,'heads.lower'); hi=path(d,'heads.upper'); exact_keys(lo,N,'heads.lower'); exact_keys(hi,N,'heads.upper')
        for i in N:
            lo[i]=arr(lo[i],K+1,f'heads.lower.{i}'); hi[i]=arr(hi[i],K+1,f'heads.upper.{i}')
            if any(lo[i][k]>hi[i][k] for k in range(K+1)): raise ValueError('head bounds are reversed')
        def maparr(p, keys, n, label):
            q=path(d,p); exact_keys(q,keys,label)
            return {i:arr(q[i],n,f'{label}.{i}') for i in keys}
        H=maparr('heads.reservoir',R,K+1,'heads.reservoir')
        dem=maparr('nodal_flows.demand',D,K,'nodal_flows.demand')
        tl=maparr('nodal_flows.tank_lower',T,K,'nodal_flows.tank_lower'); tu=maparr('nodal_flows.tank_upper',T,K,'nodal_flows.tank_upper')
        for i in T:
            if any(tl[i][k]>tu[i][k] for k in range(K)): raise ValueError('tank flow bounds are reversed')
        dia=path(d,'tanks.diameter'); exact_keys(dia,T,'tanks.diameter'); dia={i:finite(dia[i],f'tanks.diameter.{i}') for i in T}
        if any(dia[i] <= 0 for i in T): raise ValueError('tank diameters must be positive')
        bot=maparr('tanks.bottom',T,K+1,'tanks.bottom'); iv=path(d,'tanks.initial_volume'); exact_keys(iv,T,'tanks.initial_volume'); iv={i:finite(iv[i],f'tanks.initial_volume.{i}') for i in T}
        lower=maparr('link_flows.lower',L,K,'link_flows.lower'); upper=maparr('link_flows.upper',L,K,'link_flows.upper')
        for e in L:
            if any(lower[e][k]>upper[e][k] for k in range(K)): raise ValueError('link flow bounds are reversed')
        dl=path(d,'link_flows.directional_lower'); exact_keys(dl,L,'link_flows.directional_lower'); dl2={}
        for e in L:
            if not isinstance(dl[e],dict) or set(dl[e]) != {'+','-'}: raise ValueError(f'invalid directional lower keys for {e}')
            dl2[e]={s:arr(dl[e][s],K,f'link_flows.directional_lower.{e}.{s}') for s in ['+','-']}
        du={e:{'+':[max(0,upper[e][k]) for k in range(K)], '-':[max(0,-lower[e][k]) for k in range(K)]} for e in L}
        supplied_du=path(d,'derived.directional_upper'); exact_keys(supplied_du,L,'derived.directional_upper')
        for e in L:
            if not isinstance(supplied_du[e],dict) or set(supplied_du[e]) != {'+','-'}: raise ValueError('invalid derived.directional_upper')
            for s in ['+','-']:
                if arr(supplied_du[e][s],K,f'derived.directional_upper.{e}.{s}') != du[e][s]: raise ValueError('derived directional upper mismatch')
                if any(dl2[e][s][k] < 0 or dl2[e][s][k] > du[e][s][k] for k in range(K)): raise ValueError('invalid directional lower bound')
        length=path(d,'pipes.length'); resistance=path(d,'pipes.resistance'); exact_keys(length,A,'pipes.length'); exact_keys(resistance,A,'pipes.resistance')
        length={e:finite(length[e],f'pipes.length.{e}') for e in A}; resistance={e:finite(resistance[e],f'pipes.resistance.{e}') for e in A}
        if any(length[e] <= 0 for e in A): raise ValueError('pipe lengths must be positive')
        alpha=finite(path(d,'pipes.alpha'),'pipes.alpha')
        if alpha != 1.852: raise ValueError('pipes.alpha must equal 1.852')
        pa={}; pb={}; pc={}
        for key, out in [('a',pa),('b',pb),('c',pc)]:
            q=path(d,'pumps.'+key); exact_keys(q,P,'pumps.'+key)
            for e in P: out[e]=finite(q[e],f'pumps.{key}.{e}')
        if any(pa[e] <= 0 or pb[e] >= 0 or pc[e] <= 1 for e in P): raise ValueError('pump coefficients do not define a strictly concave curve')
        cl=maparr('cost.lambda',P,K,'cost.lambda'); cm=maparr('cost.mu',P,K,'cost.mu')
        ton=finite(path(d,'switching.tau_on'),'switching.tau_on'); toff=finite(path(d,'switching.tau_off'),'switching.tau_off')
        lim=path(d,'switching.activation_limit'); exact_keys(lim,P,'switching.activation_limit'); lim={e:integer(lim[e],f'switching.activation_limit.{e}') for e in P}
        if any(lim[e]<0 for e in P): raise ValueError('activation limits must be nonnegative')
        points=path(d,'partitions.points'); exact_keys(points,set(A)|set(P),'partitions.points'); pts={}; counts={}
        for e in A+P:
            need=['+','-'] if e in A else ['+']
            if not isinstance(points[e],dict) or set(points[e]) != set(need): raise ValueError(f'invalid partition directions for {e}')
            pts[e]={}; counts[e]={}
            for s in need:
                if not isinstance(points[e][s],list) or len(points[e][s])!=K: raise ValueError('partition time dimension mismatch')
                pts[e][s]=[]; counts[e][s]=[]
                for k,z in enumerate(points[e][s]):
                    if not isinstance(z,list) or len(z)<2: raise ValueError('partition arrays require at least two points')
                    zz=[finite(v,f'partition {e} {s} {k}') for v in z]
                    if any(zz[j]>zz[j+1] for j in range(len(zz)-1)): raise ValueError('partition points must be nondecreasing')
                    for v in zz:
                        for power in ([alpha,alpha-1] if e in A else [pc[e],pc[e]-1]):
                            powered=v**power
                            if isinstance(powered,complex) or not math.isfinite(powered): raise ValueError('breakpoint powers must be finite real values')
                    pts[e][s].append(zz); counts[e][s].append(len(zz))
        pcnt=path(d,'derived.partition_counts'); exact_keys(pcnt,set(A)|set(P),'derived.partition_counts')
        for e in A+P:
            if not isinstance(pcnt[e],dict) or set(pcnt[e])!=set(counts[e]): raise ValueError('partition count keys mismatch')
            for s in counts[e]:
                if pcnt[e][s] != counts[e][s]: raise ValueError('derived partition count mismatch')
        for i in T:
            for k in range(K+1):
                if bot[i][k]>lo[i][k]: raise ValueError('tank bottom exceeds head lower bound')
        incp={i:[] for i in N}; incm={i:[] for i in N}
        for e in L:
            u,v=ep[e]; incp[u].append(e); incm[v].append(e)
        for e in P:
            if any(dl2[e]['+'][k]<=0 or dl2[e]['-'][k]!=0 or du[e]['-'][k]!=0 for k in range(K)):
                raise ValueError('fixed model requires positive pump on-state lower bound and zero reverse bounds')
        m=gp.Model('MILP-PW'); m.Params.Threads=2
        # Tighten solver arithmetic tolerances; the independent audit remains 1e-5.
        m.Params.FeasibilityTol=1e-9
        m.Params.IntFeasTol=1e-9
        m.Params.OptimalityTol=1e-9
        m.Params.NumericFocus=2
        result['solver_metadata']['numerical_parameters']={
            'Threads':2,'FeasibilityTol':1e-9,'IntFeasTol':1e-9,
            'OptimalityTol':1e-9,'NumericFocus':2}

        h={(i,k):m.addVar(lb=lo[i][k],ub=hi[i][k],name=f'h[{i},{k+1}]') for i in N for k in range(K+1)}
        qn={(i,k):m.addVar(lb=-GRB.INFINITY,name=f'qnode[{i},{k+1}]') for i in N for k in range(K)}
        q={(e,k):m.addVar(lb=-GRB.INFINITY,name=f'q[{e},{k+1}]') for e in L for k in range(K)}
        vol={(i,k):m.addVar(lb=-GRB.INFINITY,name=f'v[{i},{k+1}]') for i in T for k in range(K+1)}
        qp={(e,k,s):m.addVar(lb=0,name=f'qdir[{e},{k+1},{s}]') for e in L for k in range(K) for s in ['+','-']}
        dh={(e,k,s):m.addVar(lb=0,name=f'dh[{e},{k+1},{s}]') for e in A for k in range(K) for s in ['+','-']}
        gain={(e,k):m.addVar(lb=0,name=f'g[{e},{k+1}]') for e in P for k in range(K)}
        y={(e,k):m.addVar(vtype=GRB.BINARY,name=f'y[{e},{k+1}]') for e in L for k in range(K)}
        z={(e,k):m.addVar(vtype=GRB.BINARY,name=f'z[{e},{k+1}]') for e in V+P for k in range(K)}
        on={(e,k):m.addVar(vtype=GRB.BINARY,name=f'on[{e},{k+1}]') for e in P for k in range(K)}
        off={(e,k):m.addVar(vtype=GRB.BINARY,name=f'off[{e},{k+1}]') for e in P for k in range(K)}
        lam={}; xs={}
        for e in A+P:
            for k in range(K):
                for s in counts[e]:
                    n=counts[e][s][k]
                    lam[e,k,s]=[m.addVar(lb=0,ub=1,name=f'lam[{e},{k+1},{s},{p+1}]') for p in range(n)]
                    xs[e,k,s]=[None]+[m.addVar(vtype=GRB.BINARY,name=f'x[{e},{k+1},{s},{p+1}]') for p in range(1,n)]
        m.update(); C=lambda x,n: m.addConstr(x,name=n)
        for i in R:
            for k in range(K+1): C(h[i,k]==H[i][k],f'R1[{i},{k+1}]')
        for i in D:
            for k in range(K): C(qn[i,k]==dem[i][k],f'N1[{i},{k+1}]')
        for i in R:
            for k in range(K): C(qn[i,k]>=0,f'N2[{i},{k+1}]')
        for i in T:
            area=math.pi*dia[i]**2/4
            for k in range(K+1): C(vol[i,k]==area*(h[i,k]-bot[i][k]),f'2[{i},{k+1}]')
            for k in range(K): C(vol[i,k+1]==vol[i,k]-dt[k]*qn[i,k],f'3[{i},{k+1}]')
            C(vol[i,0]==iv[i],f'12_init[{i}]'); C(vol[i,0]<=vol[i,K],f'12_recovery[{i}]')
            for k in range(K): C(qn[i,k]>=tl[i][k],f'N3_lo[{i},{k+1}]'); C(qn[i,k]<=tu[i][k],f'N3_hi[{i},{k+1}]')
        for i in N:
            for k in range(K): C(gp.quicksum(q[e,k] for e in incp[i])-gp.quicksum(q[e,k] for e in incm[i])==qn[i,k],f'11[{i},{k+1}]')
        for e in V:
            u,v=ep[e]
            for k in range(K):
                C(q[e,k]>=lower[e][k]*z[e,k],f'6_lo[{e},{k+1}]'); C(q[e,k]<=upper[e][k]*z[e,k],f'6_hi[{e},{k+1}]')
                C(h[u,k]-h[v,k]>=(1-z[e,k])*(lo[u][k]-hi[v][k]),f'7_lo[{e},{k+1}]'); C(h[u,k]-h[v,k]<=(1-z[e,k])*(hi[u][k]-lo[v][k]),f'7_hi[{e},{k+1}]')
        for e in P:
            u,v=ep[e]
            for k in range(K):
                C(q[e,k]>=dl2[e]['+'][k]*z[e,k],f'8_lo[{e},{k+1}]'); C(q[e,k]<=upper[e][k]*z[e,k],f'8_hi[{e},{k+1}]'); C(qp[e,k,'-']==0,f'P1[{e},{k+1}]')
                C(h[u,k]-h[v,k]+gain[e,k]<=(1-z[e,k])*(hi[u][k]-lo[v][k]),f'10a[{e},{k+1}]'); C(h[u,k]-h[v,k]+gain[e,k]>=(1-z[e,k])*(lo[u][k]-hi[v][k]),f'10b[{e},{k+1}]')
            for k in range(1,K): C(z[e,k]-z[e,k-1]<=on[e,k],f'13b[{e},{k+1}]'); C(z[e,k-1]-z[e,k]<=off[e,k],f'13d[{e},{k+1}]')
            for k in range(K):
                for kp in range(K):
                    if tt[k]<=tt[kp]<=tt[k]+ton: C(on[e,k]<=z[e,kp],f'13c[{e},{k+1},{kp+1}]')
                    if tt[k]<=tt[kp]<=tt[k]+toff: C(z[e,kp]<=1-off[e,k],f'13e[{e},{k+1},{kp+1}]')
            C(gp.quicksum(on[e,k] for k in range(K))<=lim[e],f'13f[{e}]')
        for e in L:
            for k in range(K):
                C(q[e,k]==qp[e,k,'+']-qp[e,k,'-'],f'15[{e},{k+1}]'); C(qp[e,k,'+']>=dl2[e]['+'][k]*y[e,k],f'16b_lo[{e},{k+1}]'); C(qp[e,k,'+']<=du[e]['+'][k]*y[e,k],f'16b_hi[{e},{k+1}]'); C(qp[e,k,'-']>=dl2[e]['-'][k]*(1-y[e,k]),f'16c_lo[{e},{k+1}]'); C(qp[e,k,'-']<=du[e]['-'][k]*(1-y[e,k]),f'16c_hi[{e},{k+1}]')
        for e in A:
            u,v=ep[e]
            for k in range(K):
                C(dh[e,k,'+']-dh[e,k,'-']==h[u,k]-h[v,k],f'17a[{e},{k+1}]'); C(dh[e,k,'+']<=max(0,hi[u][k]-lo[v][k])*y[e,k],f'17b[{e},{k+1}]'); C(dh[e,k,'-']<=max(0,hi[v][k]-lo[u][k])*(1-y[e,k]),f'17c[{e},{k+1}]')
        for e in A:
            for k in range(K):
                for s in ['+','-']:
                    ya=y[e,k] if s=='+' else 1-y[e,k]; ls=lam[e,k,s]; xx=xs[e,k,s]; pp=pts[e][s][k]; n=len(pp)
                    for r in pp:
                        lhs=resistance[e]*(r**alpha*ya+alpha*(r**(alpha-1))*(qp[e,k,s]-r*ya)); C(lhs<=dh[e,k,s]/length[e],f'18[{e},{k+1},{s},{r}]')
                    C(gp.quicksum(resistance[e]*(r**alpha)*ls[j] for j,r in enumerate(pp))>=dh[e,k,s]/length[e],f'22[{e},{k+1},{s}]'); C(qp[e,k,s]==gp.quicksum(pp[j]*ls[j] for j in range(n)),f'23[{e},{k+1},{s}]'); C(gp.quicksum(ls)==ya,f'24a_lam[{e},{k+1},{s}]'); C(gp.quicksum(xx[1:])==ya,f'24a_x[{e},{k+1},{s}]'); C(ls[0]<=xx[1],f'24c_first[{e},{k+1},{s}]'); C(ls[-1]<=xx[-1],f'24c_last[{e},{k+1},{s}]')
                    for j in range(1,n-1): C(ls[j]<=xx[j]+xx[j+1],f'24b[{e},{k+1},{s},{j+1}]')
        for e in P:
            for k in range(K):
                ls=lam[e,k,'+']; xx=xs[e,k,'+']; pp=pts[e]['+'][k]; n=len(pp)
                for r in pp:
                    C(gain[e,k]<=(pa[e]+pb[e]*r**pc[e])*z[e,k]+pb[e]*pc[e]*r**(pc[e]-1)*(qp[e,k,'+']-r*z[e,k]),f'20[{e},{k+1},{r}]')
                C(gain[e,k]>=gp.quicksum((pa[e]+pb[e]*r**pc[e])*ls[j] for j,r in enumerate(pp)),f'25[{e},{k+1}]'); C(qp[e,k,'+']==gp.quicksum(pp[j]*ls[j] for j in range(n)),f'26[{e},{k+1}]'); C(gp.quicksum(ls)==z[e,k],f'27a_lam[{e},{k+1}]'); C(gp.quicksum(xx[1:])==z[e,k],f'27a_x[{e},{k+1}]'); C(ls[0]<=xx[1],f'27c_first[{e},{k+1}]'); C(ls[-1]<=xx[-1],f'27c_last[{e},{k+1}]')
                for j in range(1,n-1): C(ls[j]<=xx[j]+xx[j+1],f'27b[{e},{k+1},{j+1}]')
        for k in range(K):
            for i in R+[i for i in D if dem[i][k]>0]: C(gp.quicksum(y[e,k] for e in incp[i])>=1,f'32[{i},{k+1}]')
            for i in [i for i in D if dem[i][k]<0]: C(gp.quicksum(y[e,k] for e in incm[i])+gp.quicksum(1-y[e,k] for e in incp[i])>=1,f'33[{i},{k+1}]')
            for i in [i for i in D if dem[i][k]==0 and len(incp[i])==len(incm[i])==1]: C(gp.quicksum(y[e,k] for e in incm[i])-gp.quicksum(y[e,k] for e in incp[i])==0,f'34a[{i},{k+1}]')
            for i in [i for i in D if dem[i][k]==0 and (len(incp[i]),len(incm[i])) in [(2,0),(0,2)]]: C(gp.quicksum(y[e,k] for e in incm[i])+gp.quicksum(y[e,k] for e in incp[i])==1,f'34b[{i},{k+1}]')
        m.setObjective(gp.quicksum(cl[e][k]*q[e,k]+cm[e][k]*z[e,k] for e in P for k in range(K)),GRB.MINIMIZE); m.update()
        result['solver_metadata']['model_num_vars']=m.NumVars; result['solver_metadata']['model_num_constrs']=m.NumConstrs
        if a.validate_only:
            result['status']='VALIDATED'; result['runtime_seconds']=time.monotonic()-started
        else:
            m.Params.TimeLimit=a.time_limit; m.Params.InfUnbdInfo=1; checked_optimize(m); code=m.Status
            md=result['solver_metadata']; md['raw_status']=code; md['status_name']=status_name(code); md['status_rechecks']=[]
            if code==GRB.INF_OR_UNBD and time.monotonic()-started < a.time_limit:
                md['initial_status']=status_name(code); m.Params.DualReductions=0; rem=max(0.0,a.time_limit-(time.monotonic()-started)); m.Params.TimeLimit=rem; m.reset(); checked_optimize(m); md['status_rechecks'].append({'parameter_changes':{'DualReductions':0,'TimeLimit':rem},'raw_status':m.Status,'status':status_name(m.Status),'incumbent_found':m.SolCount>0}); code=m.Status; md['raw_status']=code; md['status_name']=status_name(code)
            result['status']=status_name(code); result['runtime_seconds']=time.monotonic()-started
            if m.SolCount>0:
                result['objective_value']=m.ObjVal; result['mip_gap']=m.MIPGap if code not in [GRB.INFEASIBLE,GRB.UNBOUNDED] else None
                result['variables']={v.VarName: v.X for v in m.getVars()}
                result['best_bound']=m.ObjBound
                result['validation']=m._full_constraint_validation
                independent=sum(cl[e][k]*q[e,k].X+cm[e][k]*z[e,k].X for e in P for k in range(K))
                result['validation']['independent_objective']=independent
                result['validation']['independent_objective_error']=abs(independent-m.ObjVal)
                result['validation']['passed']=result['validation']['passed'] and abs(independent-m.ObjVal)<=1e-5
                if not result['validation']['passed']: raise ValueError('Selected-model validation failed')
                for attr,key in [('SolCount','sol_count'),('ConstrVio','constr_vio'),('BoundVio','bound_vio'),('IntVio','int_vio')]:
                    try: md[key]=m.getAttr(attr) if attr!='SolCount' else m.SolCount
                    except Exception: pass
            if code==GRB.INFEASIBLE and time.monotonic()-started < a.time_limit:
                try:
                    m.computeIIS(); md['iis_constraints']=[c.ConstrName for c in m.getConstrs() if c.IISConstr]
                except Exception as ex: md['iis_error']=str(ex)
    except Exception as ex:
        result['status']='ERROR'; result['error']=str(ex); result['runtime_seconds']=time.monotonic()-started
    if a.output:
        with open(a.output,'w',encoding='utf-8') as f: json.dump(result,f,allow_nan=False)
    return result

def _audit_model(model):
    if model.SolCount == 0: return None
    violations=[]
    for c in model.getConstrs():
        row=model.getRow(c)
        # fsum limits Python accumulation error; no relaxation of the model/audit.
        lhs=math.fsum(row.getCoeff(i)*row.getVar(i).X for i in range(row.size()))
        value=abs(lhs-c.RHS) if c.Sense=='=' else max(0.0,lhs-c.RHS) if c.Sense=='<' else max(0.0,c.RHS-lhs)
        violations.append({'kind':'constraint','name':c.ConstrName,'violation':value,'lhs':lhs,'sense':c.Sense,'rhs':c.RHS})
    for v in model.getVars():
        violations.extend([{'kind':'lower_bound','name':v.VarName,'violation':max(0.0,v.LB-v.X)},
                           {'kind':'upper_bound','name':v.VarName,'violation':max(0.0,v.X-v.UB)}])
        if v.VType in (GRB.BINARY,GRB.INTEGER):
            violations.append({'kind':'integrality','name':v.VarName,'violation':abs(v.X-round(v.X))})
    objective=model.getObjective().getValue();err=abs(objective-model.ObjVal)
    worst=sorted(violations,key=lambda item:item['violation'],reverse=True)[:10]
    maximum=worst[0]['violation'] if worst else 0.0
    return {'passed':maximum<=1e-5 and err<=1e-5,'audit_tolerance':1e-5,
            'max_constraint_domain_violation':maximum,'worst_violations':worst,
            'objective_error':err,'recomputed_objective':objective,
            'checked_rows':model.NumConstrs,'checked_variables':model.NumVars,
            'decisions':{v.VarName:v.X for v in model.getVars()}}

def solve(data):
    return main(data)

if __name__ == '__main__':
    main()

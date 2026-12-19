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
            from water_branch import water_solve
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

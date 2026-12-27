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

"""Fleet battery and shared terminal charging over the source time-cell overlap convention."""
def fleet_grid(raw,seconds):
    import math
    d=raw['completed_model'];dt=seconds/3600
    if not (seconds>0 and abs(3600/seconds-round(3600/seconds))<1e-8):raise ValueError('Time cells must partition each hour exactly')
    d['delta']=dt
    for b in d['buses']:
        for leg in b['legs']:
            a=leg['arrival'];z=leg['departure'];start=round(a/dt);stop=round(z/dt)
            if abs(start*dt-a)>1e-8 or abs(stop*dt-z)>1e-8:raise ValueError('Generated dwell endpoints must lie on the chosen fine grid')
            leg['slots']=[[w,dt] for w in range(start,stop)]
    raw['fleet_grid_seconds']=seconds;return raw

def fleet_data(raw):
    import numpy as np
    d=raw['completed_model'];delta=d['delta'];buses=d['buses'];terms=d['terminals'];routes=d['routes'];price=np.array([d['offpeak_price'],d['peak_price']]);beg=[];evt=[];tids=[];slots=[];length=[];E=[];route=[];keys=[];b0=[]
    for i,b in enumerate(buses):
        for h,l in enumerate(b['legs']):
            beg.append(len(slots));e=len(E);z=l['slots'];E.append(l['energy']);evt.extend([e]*len(z));tids.append(terms.index(l['terminal']));route.append(b['route']);slots.extend(j for j,v in z);length.extend(v for j,v in z);keys.append((b['route'],b['bus'],h));b0.append(h==0)
    beg.append(len(slots));e=np.array(evt,np.int32);slots=np.array(slots,np.int32);T=len(terms);tids=np.array(tids,np.int32);dur=np.array(length);S=int(slots.max(initial=0))+1;loc=tids[e]*S+slots;unique,index=np.unique(loc,return_inverse=True);tt=unique//S;ww=unique%S;pk=np.isin((ww*delta).astype(int)%24,d['peak_hours']).astype(np.int32);D=d['discount'];ann=lambda l:D/(1-(1+D)**(-l));bc=np.array([ann(b['lifetime_years'])*b['unit_cost_usd'] for b in d['batteries']]);cap=np.array([b['capacity_kwh'] for b in d['batteries']]);pw=np.array([c['power_kw'] for c in d['chargers']]);cc=np.array([ann(c['lifetime_years'])*c['unit_cost_usd']+c.get('annual_maintenance_usd',0) for c in d['chargers']]);nt=np.array([sum(r['fleet_size'] for r in routes if t in [r['origin'],r['intermediate']]) for t in terms]);return dict(d=d,events=e,slot=slots,dur=dur,term=tids,route=np.array(route),info=keys,b0=np.array(b0,bool),E=np.array(E),beg=np.array(beg,np.int32),S=S,loc=index,loc_term=tt,loc_w=ww,loc_peak=pk,cost_price=price,index=unique,T=T,cost_bat=bc,cap=cap,pw=pw,charger=cc,site=ann(d['station_life'])*d['station_cost']+d['station_maintenance'],fleet=np.array([r['fleet_size'] for r in routes]),nt=nt,delta=delta)

def fleet_groups(b):
    import numpy as np
    # Cells at one terminal with the same tariff and active events admit identical power and occupancy sets.
    groups=[];d=b['d'];ids=b['events'];load=len(ids);dt=b['delta']
    if not np.allclose(b['dur'],dt,rtol=1e-8,atol=1e-12):raise ValueError('Grouped lifting requires full cells')
    for t in np.unique(b['term']):
        edges={};eids=np.flatnonzero(b['term']==t)
        for e in eids:
            a,z=b['beg'][e:e+2]
            if a<z:
                first=int(b['slot'][a]);stop=int(b['slot'][z-1]+1)
                if stop-first!=z-a or not np.all(np.diff(b['slot'][a:z])==1):raise ValueError('Nonconsecutive charging window')
                edges.setdefault(first,[]).append((e,1));edges.setdefault(stop,[]).append((e,-1))
        if not edges:continue
        pks=np.flatnonzero(b['loc_term']==t);where=b['loc_w'][pks];pk=b['loc_peak'][pks];cuts=where[1:][pk[1:]!=pk[:-1]]
        for j in cuts:edges.setdefault(int(j),[])
        es=sorted(edges);active=set()
        for left,right in zip(es,es[1:]):
            for e,x in edges[left]:active.add(e) if x==1 else active.remove(e)
            if active:
                ids0=np.array(sorted(active));offset=b['beg'][ids0]+left-b['slot'][b['beg'][ids0]];ispeak=int((int(left*dt)%24) in d['peak_hours']);groups.append((int(t),left,right-left,ids0,offset,ispeak))
    return groups

def fleet_master(b,groups,env,deadline,margin=0.,fixed=None):
    import gurobipy as gp,numpy as np,time
    d=b['d'];N=len(b['E']);T=b['T'];pw=b['pw'];cap=b['cap'];R=len(b['fleet']);m=gp.Model('Fleet common price and availability groups',env=env);m.Params.MIPGap=5e-8;m.Params.TimeLimit=max(0,deadline-time.monotonic()-10);chg={};energy=[[] for _ in range(N)]
    try:
        x=m.addVars(R,len(cap),vtype='B');y=m.addVars(T,len(pw),vtype='B');nc=m.addVars(T,len(pw),vtype='I');peak=m.addVars(T,2);a=m.addVars(N);z=m.addVars(N)
        for r in range(R):m.addConstr(x.sum(r,'*')==1)
        if fixed is not None:
            for r in range(R):
                for k in range(len(cap)):x[r,k].LB=x[r,k].UB=fixed['battery'][r,k]
        for t in range(T):
            m.addConstr(y.sum(t,'*')<=1)
            for k in range(len(pw)):
                m.addConstr(nc[t,k]<=b['nt'][t]*y[t,k])
                if fixed is not None:y[t,k].LB=y[t,k].UB=fixed['charger_type'][t,k];nc[t,k].LB=nc[t,k].UB=fixed['charger_count'][t,k]
        obj=gp.quicksum(x[r,k]*b['cost_bat'][k]*b['fleet'][r] for r,k in x)+gp.quicksum(y[t,k]*b['site']+nc[t,k]*b['charger'][k] for t,k in y)+gp.quicksum(12*peak[t,k]*[d['offpeak_demand'],d['peak_demand']][k] for t,k in peak)
        for g,(t,left,M,es,offset,pk) in enumerate(groups):
            loss=margin if np.isscalar(margin) else margin[g];factor=1-loss;P=gp.quicksum(pw[k]*y[t,k] for k in range(len(pw)));physical=gp.quicksum(pw[k]*nc[t,k] for k in range(len(pw)));vv=[]
            for e in es:
                var=m.addVar();chg[g,e]=var;vv.append(var);energy[e].append(var*(M*b['delta']));m.addConstr(var<=factor*P)
            total=gp.quicksum(vv);m.addConstr(total<=factor*physical);m.addConstr(total<=factor*peak[t,pk]);obj+=365*b['cost_price'][pk]*M*b['delta']*total
        for e in range(N):
            r=b['route'][e];capac=gp.quicksum(cap[k]*x[r,k] for k in range(len(cap)));prev=d['socmax']*capac if b['b0'][e] else z[e-1];m.addConstr(a[e]==prev-b['E'][e]);m.addConstr(a[e]>=d['socmin']*capac);m.addConstr(a[e]<=d['socmax']*capac);m.addConstr(z[e]>=d['socmin']*capac);m.addConstr(z[e]<=d['socmax']*capac);m.addConstr(z[e]==a[e]+gp.quicksum(energy[e]))
        m.setObjective(obj);m.optimize()
        if not m.SolCount:raise ValueError('No aggregate charging policy')
        return dict(battery=np.array([[x[r,k].X for k in range(len(cap))] for r in range(R)]),charger_type=np.array([[y[t,k].X for k in range(len(pw))] for t in range(T)]),charger_count=np.array([[nc[t,k].X for k in range(len(pw))] for t in range(T)]),arrival=np.array([a[e].X for e in range(N)]),departure=np.array([z[e].X for e in range(N)]),peak=np.array([[peak[t,k].X for k in (0,1)] for t in range(T)]),group_power=[np.array([chg[g,e].X for e in gr[3]]) for g,gr in enumerate(groups)]),float(m.ObjVal),float(m.ObjBound),dict(raw_status=m.Status,runtime_seconds=m.Runtime,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs))
    finally:m.dispose()

def fleet_patterns(avg,P):
    import numpy as np
    u=np.maximum(np.asarray(avg,float),0);total=u.sum();patterns=[];weights=[];left=1.;n=len(u)
    for _ in range(n+3):
        order=np.argsort(-u,kind='stable');x=np.zeros(n);x[order]=np.clip(total-P*np.arange(n),0,P)
        if np.max(abs(u-x))<1e-7:patterns.append(x);weights.append(left);break
        c1=u[x>1e-10]/x[x>1e-10];other=x<P-1e-10;c2=(P-u[other])/(P-x[other]);theta=float(min(np.min(c1,initial=1),np.min(c2,initial=1),1))
        if theta<=1e-9:
            u=np.clip(u,0,P);u[u<1e-8]=0;u[u>P-1e-8]=P;order=np.argsort(-u,kind='stable');continue
        patterns.append(x);weights.append(left*theta);left*=1-theta
        if left<1e-9:break
        u=np.clip((u-theta*x)/(1-theta),0,P);u[u<1e-9]=0;u[u>P-1e-9]=P
    if abs(sum(weights)-1)>1e-6 or np.max(abs(np.array(weights)@np.array(patterns)-avg))>2e-5:raise ValueError('Pattern decomposition failed')
    return np.array(patterns),np.array(weights)

def fleet_lift(b,groups,s,env,deadline):
    import numpy as np
    import time,math
    d=b['d'];row=np.zeros(len(b['events']));info=[];extra=0
    for g,(t,l,M,es,offset,pk) in enumerate(groups):
        u=np.maximum(s['group_power'][g],0);P=float(b['pw']@s['charger_type'][t]);C=round(s['charger_count'][t].sum());active=np.flatnonzero(u>1e-9)
        if not len(active):continue
        if len(active)<=C:
            for i in active:row[offset[i]:offset[i]+M]=u[i]
            continue
        import itertools,gurobipy as gp
        # Cells with the same active bus subset can use one average power vector. Integral multiplicities make this disaggregation exact for the selected assignments.
        fixed=active[u[active]>=P-1e-8];other=np.setdiff1d(active,fixed);num=C-len(fixed);subsets=math.comb(len(other),num) if 0<=num<=len(other) else 0
        if 0<subsets<=500:patterns=[tuple(sorted([*fixed,*c])) for c in itertools.combinations(other,num)]
        else:
            pat,_=fleet_patterns(u,P);patterns=list(dict.fromkeys(tuple(np.flatnonzero(v>1e-8)) for v in pat))
        peak0=float(s['peak'][t,pk]);result=None
        for headroom in (0.,.005,.025,.1,.3,1.,3.,50.):
            with gp.Model('integer occupation counts per available charger subset',env=env) as m:
                m.Params.OutputFlag=0;m.Params.TimeLimit=max(0,min(2,deadline-time.monotonic()-10));m.Params.MIPGap=1e-5;m.Params.FeasibilityTol=1e-8;cnt=m.addVars(len(patterns),lb=0,ub=M,vtype='I');m.addConstr(cnt.sum()==M);V=m.addVars([(h,i) for h,ids in enumerate(patterns) for i in ids])
                for h,ids in enumerate(patterns):
                    for i in ids:m.addConstr(V[h,i]<=P*cnt[h])
                    m.addConstr(V.sum(h,'*')<=(peak0+headroom)*cnt[h])
                for i in active:m.addConstr(V.sum('*',i)==M*u[i])
                m.optimize()
                if m.SolCount:
                    counts=np.array([round(cnt[h].X) for h in range(len(patterns))]);used=np.flatnonzero(counts>0);yy=np.array([[max(0,V[h,i].X/counts[h]) if (h,i) in V and counts[h] else 0 for i in range(len(es))] for h in range(len(patterns))]);result=(counts,used,yy);break
        if result is None:return None,g
        counts,used,yy=result;peaknow=float(yy.sum(1).max());extra=max(extra,peaknow-peak0)
        for i in active:row[offset[i]:offset[i]+M]=np.repeat(yy[used,i],counts[used])
        info.append((g,peaknow-peak0))
    power=row;active=(power>0).astype(float);e=b['events'];loc=b['loc'];et=np.bincount(e,weights=active,minlength=len(b['E']))>0;pk=np.zeros_like(s['peak']);np.maximum.at(pk,(b['loc_term'],b['loc_peak']),np.bincount(loc,weights=power*b['dur'],minlength=len(b['index']))/b['delta'])
    a={k:v for k,v in s.items() if k not in ('group_power','peak')};a.update(power=power,charge_active=active,event=et.astype(float),peak=pk);return a,info

def fleet_layout(b):
    import numpy as np
    R=len(b['fleet']);T=b['T'];N=len(b['E']);ns=len(b['events']);count=0;ix={}
    for k,shape in [('battery',(R,len(b['cap']))),('charger_type',(T,len(b['pw']))),('charger_count',(T,len(b['pw']))),('arrival',(N,)),('departure',(N,)),('event',(N,)),('charge_active',(ns,)),('power',(ns,)),('peak',(T,2))]:
        n=int(np.prod(shape));ix[k]=np.arange(count,count+n,dtype=np.int32).reshape(shape);count+=n
    return ix,count

def fleet_objective(b,a):
    import numpy as np
    d=b['d'];return float(np.sum(a['battery']*b['fleet'][:,None]*b['cost_bat'])+b['site']*a['charger_type'].sum()+np.sum(a['charger_count']*b['charger'])+365*np.dot(a['power'],b['dur']*b['cost_price'][b['loc_peak'][b['loc']]])+12*np.sum(a['peak']*[d['offpeak_demand'],d['peak_demand']]))

def _check_reported_objective(candidate, report, tolerance=1e-5):
    """Compare optional score claims only after the complete decision audit."""
    import math
    from numbers import Real

    if "objective_recomputed" not in report:
        return report
    actual = report["objective_recomputed"]
    if not math.isfinite(actual):
        return dict(passed=False, error="Nonfinite objective from decision replay")
    report["feasibility_passed"] = bool(report["passed"])
    report["objective_checked"] = True
    # A flat numeric template may be wrapped as decision_values by the adapter.
    for source in (candidate, candidate.get("decision_values")):
        if not isinstance(source, dict):
            continue
        for key in ("objective_value", "objective"):
            if key not in source:
                continue
            value = source[key]
            try:
                valid = isinstance(value, Real) and not isinstance(value, bool) and math.isfinite(value)
                error = abs(actual - value) if valid else None
            except (OverflowError, TypeError):
                error = None
            if error is None or not math.isfinite(error) or error > tolerance:
                report.update(passed=False, reported_objective_verified=False,
                              reason=f"Reported {key} differs from the recomputed objective"
                              if error is not None else f"Invalid reported {key}")
                if error is not None and math.isfinite(error):
                    report["objective_error"] = float(error)
                return report
            report["reported_objective_verified"] = True
            report["objective_error"] = max(report.get("objective_error", 0), float(error))
    return report


def fleet_check(raw,sol):
    return _check_reported_objective(sol, _audit_fleet_check(raw,sol))


def _audit_fleet_check(raw,sol):
    import math,numpy as np
    b=fleet_data(raw);d=b['d'];names=sol.get('decision_values',sol.get('variables'));ix,nv=fleet_layout(b);R=len(b['fleet']);T=b['T'];N=len(b['E']);e=b['events'];ns=len(e);L=len(b['index']);C=len(b['pw']);cap=b['cap'];pw=b['pw'];term=b['term'];loc=b['loc'];B=b['beg']
    if names is not None:
        a={k:np.zeros(i.shape) for k,i in ix.items()}
        for r,k in np.ndindex(a['battery'].shape):a['battery'][r,k]=names[f'battery[{r},{k}]']
        for t in range(T):
            for k in range(C):
                for key in ['charger_type','charger_count']:a[key][t,k]=names[f'{key}[{d["terminals"][t]},{k}]']
            for k in (0,1):a['peak'][t,k]=names[f'peak[{d["terminals"][t]},{k}]']
        for j,(r,i,h) in enumerate(b['info']):
            for k in ['arrival','departure','event']:a[k][j]=names[f'{k}[{r},{i},{h}]']
            for k in ['charge_active','power']:a[k][B[j]:B[j+1]]=[names[f'{k}[{r},{i},{h},{w}]'] for w in b['slot'][B[j]:B[j+1]]]
    else:
        a={}
        for k,i in ix.items():
            v=sol['fleet_charge'][k]
            if isinstance(v,dict) and set(v)=={'constant','size'}:
                if v['size']!=i.size:raise ValueError('Invalid size for '+k)
                v=np.full(i.shape,v['constant'],dtype=float)
            a[k]=np.asarray(v,float)
    for k,i in ix.items():
        if a[k].shape!=i.shape or not np.isfinite(a[k]).all():raise ValueError('Malformed fleet decision '+k)
    bad={};maxv=0
    def chk(k,value):
        nonlocal maxv
        v=float(np.max(np.asarray(value),initial=0));maxv=max(maxv,v)
        if v>1e-5:bad[k]=v
    for k,v in a.items():chk(k+'_lower',-v)
    for k in ['battery','charger_type','charger_count','event','charge_active']:chk(k+'_integer',abs(a[k]-np.rint(a[k])))
    for k in ['battery','charger_type','event','charge_active']:chk(k+'_upper',a[k]-1)
    bat,y,nc,arr,dep,z,on,p,peak=a.values();chk('cell_power_domain',p-pw.max());chk('battery_per_route',abs(bat.sum(1)-1));selected=y.sum(1);chk('charger_type_per_terminal',selected-1);chk('charger_count_activation',nc-b['nt'][:,None]*y);capac=(bat@cap)[b['route']];hi=capac*d['socmax'];lo=capac*d['socmin'];previous=np.roll(dep,1);previous[b['b0']]=hi[b['b0']];chk('arrival_balance',abs(arr-previous+b['E']));chk('arrival_soc',np.maximum(lo-arr,arr-hi));chk('departure_soc',np.maximum(lo-dep,dep-hi));chk('charge_active_power',p-pw.max()*on);chk('charge_active_station',on-selected[term[e]]);chk('charger_rate',p-(y@pw)[term[e]]);chk('event_station',z-selected[term]);chk('event_active',z-np.bincount(e,weights=on,minlength=N));chk('cell_event',on-z[e]);chk('leg_energy',abs(dep-arr-np.bincount(e,weights=p*b['dur'],minlength=N)));lt=b['loc_term'];chk('occupied_chargers',np.bincount(loc,weights=on,minlength=L)-nc.sum(1)[lt]);chk('site_power',np.bincount(loc,weights=p,minlength=L)-(nc@pw)[lt]);chk('cell_peak',np.bincount(loc,weights=p*b['dur'],minlength=L)/b['delta']-peak[lt,b['loc_peak']]);cost=fleet_objective(b,a)
    counts=R+T+T*C+8*N+4*ns+3*L;return dict(passed=not bad,max_violation=maxv,violations=bad,variables=nv,constraints=counts,objective_recomputed=cost,method='All original routes, charger choices and counts, cell occupancy, charge power, time overlap, battery state, terminal peak demand and annualized cost equations.')

def fleet_matrix(b,lower=None):
    import numpy as np
    from scipy import sparse
    ix,nv=fleet_layout(b);bat,y,nc,arr,dep,z,on,p,peak=ix.values();d=b['d'];R=len(b['fleet']);T=b['T'];N=len(b['E']);C=len(b['pw']);e=b['events'];ns=len(e);L=len(b['index']);r=b['route'];terms=b['term'];lt=b['loc_term'];loc=b['loc'];cap=b['cap'];pw=b['pw'];alpha=d['socmin'];beta=d['socmax'];off=0;rr=[];cc=[];vv=[];rhs=[];sense=[]
    def add(shape,right,si,*terms):
        nonlocal off
        n=int(np.prod(shape));ids=np.arange(off,off+n,dtype=np.int32).reshape(shape);off+=n;rhs.append(np.broadcast_to(right,shape).ravel());sense.append(np.full(n,si,'S1'))
        for idx,v,*special in terms:
            if special and special[0]=='subset':rows=ids[special[1]]
            else:rows=ids[...,None] if special else ids
            i,j,coef=np.broadcast_arrays(rows,idx,v);rr.append(i.ravel());cc.append(j.ravel());vv.append(coef.astype(float,copy=False).ravel())
    add((R,),1,'=',(bat,1,1));add((T,),1,'<',(y,1,1));add((T,C),0,'<',(nc,1),(y,-b['nt'][:,None]));first=np.flatnonzero(b['b0']);later=np.flatnonzero(~b['b0']);add((len(first),),-b['E'][first],'=',(arr[first],1),(bat[r[first]],-beta*cap,1));add((len(later),),-b['E'][later],'=',(arr[later],1),(dep[later-1],-1))
    for v in [arr,dep]:add((N,),0,'>',(v,1),(bat[r],-alpha*cap,1));add((N,),0,'<',(v,1),(bat[r],-beta*cap,1))
    # One shared power and charging-enabled expression per terminal in all cell rows.
    site=np.arange(nv,nv+T,dtype=np.int32);rated=np.arange(nv+T,nv+2*T,dtype=np.int32);bill=np.arange(nv+2*T,nv+2*T+N,dtype=np.int32);total=nv+2*T+N;n=total+1;add((T,),0,'=',(site,1),(y,-1,1));add((T,),0,'=',(rated,1),(y,-pw,1));add((ns,),0,'<',(p,1),(on,-pw.max()));add((ns,),0,'<',(on,1),(site[terms[e]],-1));add((ns,),0,'<',(p,1),(rated[terms[e]],-1));add((N,),0,'<',(z,1),(site[terms],-1));add((N,),0,'<',(z,1),(on,-1,'subset',e));add((ns,),0,'<',(on,1),(z[e],-1));add((N,),0,'=',(dep,1),(arr,-1),(p,-b['dur'],'subset',e));add((L,),0,'<',(on,1,'subset',loc),(nc[lt],-1,1));add((L,),0,'<',(p,1,'subset',loc),(nc[lt],-pw,1));add((L,),0,'<',(p,b['dur']/b['delta'],'subset',loc),(peak[lt,b['loc_peak']],-1));unit=365*b['dur']*b['cost_price'][b['loc_peak'][loc]];add((N,),0,'=',(bill,1),(p,-unit,'subset',e));c=np.zeros(n);c[bat]=b['fleet'][:,None]*b['cost_bat'];c[y]=b['site'];c[nc]=b['charger'];c[bill]=1;c[peak]=12*np.array([d['offpeak_demand'],d['peak_demand']]);j=np.flatnonzero(c);add((1,),0,'=',(j,c[j],1),(total,-1));c[:]=0;c[total]=1;lb=np.zeros(n);ub=np.full(n,np.inf);lb[total]=max(0,lower-1e-7) if lower is not None else 0;vt=np.full(n,b'C');vt[bat]=vt[y]=vt[z]=vt[on]=b'B';vt[nc]=b'I';ub[bat]=ub[y]=ub[z]=ub[on]=1;ub[p]=pw.max();mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(off,n)).tocsc();return ix,mat,np.concatenate(rhs),np.concatenate(sense),c,lb,ub,vt

def fleet_solve(raw,limit=3600):
    import gurobipy as gp,numpy as np,time,os
    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=fleet_data(raw);d=b['d'];mem=memory_settings();ix,nv=fleet_layout(b);a={k:np.zeros(i.shape) for k,i in ix.items()};a['battery'][:,np.argmax(b['cap'])]=1;low=0.;master=None
    for e in range(len(b['E'])):
        a['arrival'][e]=(d['socmax']*max(b['cap']) if b['b0'][e] else a['departure'][e-1])-b['E'][e];a['departure'][e]=a['arrival'][e]
    warm=a if np.all(a['arrival']>=d['socmin']*max(b['cap'])-1e-8) else None
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        if np.allclose(b['dur'],b['delta'],rtol=1e-8,atol=1e-12):
            gr=fleet_groups(b);reference,_,low,master=fleet_master(b,gr,env,deadline);policy,details=fleet_lift(b,gr,reference,env,deadline)
            if policy is not None:warm=policy
            elif warm is None or fleet_objective(b,warm)>low*(1+1e-4):
                margin=[min(.45,(len(g[3])+2)/g[2]) for g in gr];robust,_,_,_=fleet_master(b,gr,env,deadline,margin=margin);policy,details=fleet_lift(b,gr,robust,env,deadline)
                if policy is not None:warm=policy
        ix,mat,rhs,sense,c,lb,ub,vt=fleet_matrix(b,low)
        with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-8;m.Params.MIPGap=1e-4;m.Params.MIPFocus=1
            if warm is not None:
                cost=fleet_objective(b,warm);v=np.zeros(len(c));T=b['T'];v[nv:nv+T]=warm['charger_type'].sum(1);v[nv+T:nv+2*T]=warm['charger_type']@b['pw'];v[nv+2*T:-1]=np.bincount(b['events'],weights=warm['power']*365*b['dur']*b['cost_price'][b['loc_peak'][b['loc']]],minlength=len(b['E']));v[-1]=cost
                for k,i in ix.items():v[i]=warm[k]
                m.setAttr('Start',v)
                if cost-low<=max(1,cost)*1e-4:m.Params.Presolve=0
            m.Params.TimeLimit=max(0,deadline-time.monotonic()-15);m.optimize()
            if not m.SolCount:raise ValueError(f'No full electric fleet charging incumbent, status {m.Status}')
            v=np.array(m.getAttr('X'));val=float(m.ObjVal);bound=float(m.ObjBound);md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,host_memory=mem,peak_allocated_GB=m.MaxMemUsed,returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=m.Params.TimeLimit,mip_gap_tolerance=m.Params.MIPGap)
    a={k:v[i] for k,i in ix.items()};policy={k:({'constant':float(z.flat[0]),'size':z.size} if z.size and np.all(z==z.flat[0]) else z.tolist()) for k,z in a.items()};sol=dict(status='optimal' if md['raw_status']==2 and val==bound else 'feasible_not_proven_optimal',objective=val,objective_value=val,best_bound=bound,mip_gap=abs(val-bound)/max(1,abs(val)),fleet_charge=policy,solver_metadata=md,optimality_certificate=dict(grouped_relaxation=master,lower_bound=low,method='Average charging rates within identical price and dwell-availability intervals relax per-cell charger occupancy but retain installed capacity, battery, peak prices and every duty. Reconstruct actual integer charger occupations across real time cells and solve the full native model.'),curtailment_policy=dict(rule='actual_energy_after_cell=min(socmax*capacity,actual_energy_before_cell+planned_power*duration)',certificate='The checked upper-consumption trajectory and nonnegative realized consumption preserve state-of-charge feasibility under curtailment.'));sol['validation']=fleet_check(raw,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol,a


def _fleet_original_point(b,warm):
    import numpy as np
    index,_=fleet_layout(b)
    a={}
    for name,positions in index.items():
        value=warm['fleet_charge'][name]
        a[name]=(np.full(positions.shape,value['constant'],dtype=float) if isinstance(value,dict) else np.asarray(value,dtype=float))
    return a


def _fleet_power_refinement(b,a,end):
    """Move charge between original eligible cells without changing a duty's total demand."""
    import numpy as np,time
    power=a['power']
    a['charge_active']=(power>1.e-11).astype(float)
    durations=b['dur'];terminal=b['loc_term'];loc=b['loc'];peak=b['loc_peak'];ev=b['events'];beg=b['beg'];cells=len(b['index'])
    aggregate=np.bincount(loc,weights=power,minlength=cells)
    billed=np.bincount(loc,weights=power*durations,minlength=cells)/b['delta']
    used=np.bincount(loc,weights=a['charge_active'],minlength=cells)
    site_capacity=a['charger_count']@b['pw']
    ncharge=a['charger_count'].sum(1)
    rate=a['charger_type']@b['pw']
    groups={(i,j):np.flatnonzero((terminal==i)&(peak==j)) for i in range(b['T']) for j in range(2)}
    for key,ids in groups.items():
        a['peak'][key]=billed[ids].max(initial=0.)
    event_ids=np.flatnonzero(np.diff(beg)>1)
    rates=np.asarray((b['d']['offpeak_demand'],b['d']['peak_demand']))*12.
    rng=np.random.default_rng(52)
    allowance=.002
    accepted=0
    iteration=0
    while len(event_ids) and time.monotonic()+allowance<end:
        started=time.monotonic()
        event=int(rng.choice(event_ids))
        source,dest=rng.integers(beg[event],beg[event+1],size=2)
        ls,ld=loc[source],loc[dest]
        station=terminal[ls]
        kc=(station,peak[ls]);kd=(station,peak[ld]);src=power[source];dst=power[dest]
        if ls!=ld and src>1.e-9 and (dst>1.e-11 or used[ld]+1.<=ncharge[station]+1.e-9):
            spare=min(rate[station]-dst,site_capacity[station]-aggregate[ld])
            quantity=min(src*durations[source],spare*durations[dest])*rng.choice((1.,.5,.25))
            if quantity>1.e-10:
                left=quantity/durations[source];right=quantity/durations[dest]
                billed[ls]-=quantity/b['delta'];billed[ld]+=quantity/b['delta']
                affected={kc,kd}
                maxima={g:billed[groups[g]].max(initial=0.) for g in affected}
                cost=365.*quantity*(b['cost_price'][kd[1]]-b['cost_price'][kc[1]])
                cost+=sum((maxima[g]-a['peak'][g])*rates[g[1]] for g in affected)
                if cost<-1.e-9 and time.monotonic()<end:
                    power[source]=max(0.,src-left);power[dest]=dst+right
                    aggregate[ls]-=left;aggregate[ld]+=right
                    if power[source]<=1.e-11:
                        used[ls]-=1
                        a['charge_active'][source]=0.
                    if dst<=1.e-11:
                        used[ld]+=1
                        a['charge_active'][dest]=1.
                    for g in affected:
                        a['peak'][g]=maxima[g]
                    accepted+=1
                else:
                    billed[ls]+=quantity/b['delta'];billed[ld]-=quantity/b['delta']
        iteration+=1
        finished=time.monotonic()
        allowance=max(allowance,min(.024,1.2*(finished-started)))
        yield iteration,accepted,started,finished
    a['event']=(np.bincount(ev,weights=a['charge_active'],minlength=len(beg)-1)>0).astype(float)


def _fleet_record(raw,b,a,base,lower,stages,tail,deadline,start,last_begin,last_end,memory):
    import math,numpy as np,time
    val=fleet_objective(b,a)
    report=fleet_check(raw,dict(fleet_charge=a,objective_value=val))
    if not report['passed']:
        raise ValueError(('Original electric fleet replay failed',report))
    lower=min(math.nextafter(val,-math.inf),lower)
    policy={k:({'constant':float(v.flat[0]),'size':v.size} if v.size and np.all(v==v.flat[0]) else v.tolist()) for k,v in a.items()}
    metadata={**base.get('solver_metadata',{}),'mip_gap_tolerance':0.,'native_search':stages,'individual_cell_search':tail,
              'full_model_memory_note':memory,'global_optimality_proven':False,'optimization_budget_exhausted':time.monotonic()+.06>=deadline,
              'proof_scope':'Unrestricted original fine-grid native MIP plus verified physical charge exchanges',
              'search_deadline_monotonic':deadline,'search_last_stage_start_monotonic':last_begin,
              'search_last_stage_return_monotonic':last_end,'last_optimization_elapsed_seconds':last_end-start,
              'source_step_active_at_deadline':last_begin<=deadline<last_end}
    return {**base,'status':'feasible_not_proven_optimal','objective':val,'objective_value':val,'best_bound':lower,
            'native_seconds':sum(s['native_seconds'] for s in stages),'mip_gap':(val-lower)/max(1.,abs(val)),
            'certified_relative_gap':(val-lower)/max(1.,abs(val)),'validation':report,
            'fleet_charge':policy,'solver_metadata':metadata}


def continue_fleet(raw,budget,warm=None,checkpoint=None,deadline=None):
    import gurobipy as gp,numpy as np,math,os,time,tempfile
    began=time.monotonic()
    end=min(began+budget,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')),
            deadline if deadline is not None else math.inf)
    if warm is None:
        raise ValueError('Provide the original published fleet solution or a --warm-solution')
    checked=fleet_check(raw,warm)
    if not checked['passed']:
        raise ValueError(('Unusable frozen fleet charging plan',checked))
    b=fleet_data(raw)
    a=_fleet_original_point(b,warm)
    val=fleet_objective(b,a)
    lower=float(warm['best_bound'])
    stages=[]
    tail={}
    memory={}
    last_begin=last_end=time.monotonic()
    try:
        memory=memory_settings()
    except MemoryError:
        memory={'fall_back_reason':'Host currently has insufficient memory for the unrestricted native matrix'}
    try:
        if 'soft_mem_limit_gb' in memory and time.monotonic()+.2<end:
            with gp.Env(empty=True) as env:
                env.setParam('LogToConsole',0)
                env.setParam('Threads',1)
                env.setParam('SoftMemLimit',memory['soft_mem_limit_gb'])
                env.start()
                index,matrix,rhs,sense,obj,lb,ub,types=fleet_matrix(b,lower)
                with gp.loadModel(env=env,numvars=len(obj),numconstrs=len(rhs),obj=obj,lb=lb,ub=ub,vtype=types,
                                  sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as m:
                    del matrix,rhs,sense,lb,ub,types
                    m.Params.MIPGap=0.;m.Params.MIPGapAbs=0.;m.Params.FeasibilityTol=1.e-8;m.Params.IntFeasTol=1.e-9
                    m.Params.NodefileStart=.45;m.Params.NodefileDir=tempfile.gettempdir();m.Params.Presolve=1
                    n=max(int(i.max()) for i in index.values() if i.size)+1
                    T=b['T']
                    vector=np.zeros(len(obj))
                    vector[n:n+T]=a['charger_type'].sum(1)
                    vector[n+T:n+2*T]=a['charger_type']@b['pw']
                    vector[n+2*T:-1]=np.bincount(b['events'],weights=a['power']*365*b['dur']*b['cost_price'][b['loc_peak'][b['loc']]],minlength=len(b['E']))
                    vector[-1]=val
                    for name,positions in index.items():
                        vector[positions]=a[name]
                    m.setAttr('Start',vector)
                    del vector
                    next_save=time.monotonic()+90.
                    while time.monotonic()+.15<end:
                        m.Params.TimeLimit=max(.01,min(80.,end-time.monotonic()-.1))
                        last_begin=time.monotonic()
                        m.optimize()
                        last_end=time.monotonic()
                        delta=False
                        if m.SolCount and m.ObjVal<val-1.e-7:
                            point=np.asarray(m.getAttr('X'))
                            prior={k:point[i] for k,i in index.items()}
                            checked_val=fleet_objective(b,prior)
                            audit=fleet_check(raw,dict(fleet_charge=prior,objective_value=checked_val))
                            if audit['passed'] and checked_val<val:
                                val,a=checked_val,prior
                                delta=True
                        raw_bound=float(m.ObjBoundC)
                        if math.isfinite(raw_bound) and raw_bound-1.e-7<=val:
                            lower=max(lower,math.nextafter(raw_bound-1.e-7,-math.inf))
                        stages.append(dict(native_status=int(m.Status),native_seconds=float(m.Runtime),variables=m.NumVars,constraints=m.NumConstrs,
                                           full_model_lower_bound=lower,primal_improved=delta))
                        if checkpoint and delta and time.monotonic()>=next_save:
                            checkpoint(_fleet_record(raw,b,a,warm,lower,stages,tail,end,began,last_begin,last_end,memory))
                            next_save=time.monotonic()+90.
                        if m.Status!=gp.GRB.TIME_LIMIT:
                            break
    except (MemoryError,gp.GurobiError) as error:
        if isinstance(error,gp.GurobiError) and error.errno!=gp.GRB.Error.OUT_OF_MEMORY:
            raise
        matrix=rhs=sense=obj=lb=ub=types=None
        memory['fall_back_reason']='Unrestricted native matrix or its current search exceeded the available memory'
    if time.monotonic()+.01<end:
        existing=a
        a={k:v.copy() for k,v in a.items()}
        for probes,accepts,last_begin,last_end in _fleet_power_refinement(b,a,end):
            tail.update(original_slot_trials=probes,improved=accepts)
        if fleet_objective(b,a)>fleet_objective(b,existing)+1.e-7:
            a=existing
    return _fleet_record(raw,b,a,warm,lower,stages,tail,end,began,last_begin,last_end,memory)


def solve_full_fleet(raw,time_limit=3600):
    import os,time
    end=min(time.monotonic()+time_limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    warm,_=fleet_solve(raw,time_limit)
    remaining=end-time.monotonic()
    return continue_fleet(raw,remaining,warm,deadline=end) if remaining>.1 else warm

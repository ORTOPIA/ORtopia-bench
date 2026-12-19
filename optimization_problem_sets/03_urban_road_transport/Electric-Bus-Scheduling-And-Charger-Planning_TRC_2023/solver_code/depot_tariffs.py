"""One electric-bus timetable with investment and charging choices at distinct neighbourhood depots."""
import math
import time
import numpy as np
from scipy import sparse


def add_depots(d,extra,seed):
    rng=np.random.default_rng(seed);base=list(d['C']);T=d['T'];K=d['K'];new=[]
    if len(base)!=2 or extra<2:raise ValueError('Expected the original two city terminals and at least two new sites')
    for j in range(extra):
        c='DEPOT_%02d'%(j+1);at=base[j%len(base)];new.append(c)
        inbound=float(.45+.27*j+rng.uniform(.01,.18));outbound=inbound*float(rng.uniform(.9,1.12))
        for key in ('C','C_prime'):d[key].append(c)
        d['start'][c]='s_'+c;d['finish'][c]='f_'+c;d['F'].append('f_'+c);d['T_s'].append('s_'+c);d['T_f'].append('f_'+c)
        d['r1'][c]=d['r1'][at]*float(rng.uniform(.85,1.2));d['r2'][c]=d['r2'][at]*float(rng.uniform(.83,1.21))
        d['charger_capacity'][c]=int(math.ceil(len(T)/extra)+2);price=float(rng.uniform(.76,1.18))
        for n in d['N']:d['p'][str(n)][c]=d['p'][str(n)][at]*price
        for i in T:
            d['Tprime_i'][i].append('s_'+c);d['Tf_i'][i].append('f_'+c)
            for times,energy,spur in [('t_end','e_end',inbound),('t_start','e_start',outbound)]:
                old=float(d[times][i][at]);d[times][i][c]=old+spur
                # Both physical bus classes have different energy per minute.
                edge_rates={k:d[energy][i][at][k]/old if old>1e-8 else (.56 if k==K[0] else .68) for k in K}
                d[energy][i][c]={k:d[energy][i][at][k]+spur*rate for k,rate in edge_rates.items()}
    return dict(new_depots=new,capacity_policy='Each added terminal has a separate street access spur, physical plugs, site fixed charges and the actual local electricity tariff.')


def options(d):
    T,C,K,N=(d[k] for k in ('T','C','K','N'));q=np.array([d['q'][str(k)] for k in N]);qn=np.array([d['q_next'][str(k)] for k in N])
    vehicle=[min(d['K_i'][i],key=lambda k:d['l'][k]) for i in T]
    start=np.array([[d['b'][i]+d['d'][i]+d['t_end'][i][c]+d['lambda'] for c in C] for i in T]);end=np.zeros_like(start)
    soc=np.zeros_like(start);need=np.zeros_like(start)
    for j,(i,k) in enumerate(zip(T,vehicle)):
        for l,c in enumerate(C):
            soc[j,l]=d['D'][k]-d['e_start'][i][c][k]
            need[j,l]=d['D'][k]-soc[j,l]+d['e_d'][i][k]+d['e_end'][i][c][k]
            if need[j,l]<=0 or need[j,l]>d['D_max'] or soc[j,l]-d['e_d'][i][k]-d['e_end'][i][c][k]<d['a_low']*d['D'][k]:raise ValueError('Inadequate return-to-terminal charge')
            if any(soc[j,l]<d['e_d'][i][other]+d['e_end'][i][c][other]-1e-8 for other in K):raise ValueError('An unselected bus class violates the source row 9')
            end[j,l]=1440.-need[j,l]/d['sigma'][k]
    # Use left endpoints only: every counted tariff slot contains a physically
    # feasible, positive-energy charge. This excludes ambiguous shared endpoints.
    eligible=(q[None,None,:]>=start[:,:,None]) & (q[None,None,:]<=end[:,:,None])
    if not np.all(eligible.any(2)):raise ValueError('A candidate depot has no operational charging window')
    if 4*1440+4*d['D_max']/min(d['sigma'].values())>=d['M']:raise ValueError('Inactive source big-M rows require a separate bound')
    return vehicle,q,qn,start,end,soc,need,eligible


def schedule(d,core,static,indices,values,arrays):
    vehicle,q,qn,base,end,soc,need,eligible=options(d);T,C,N=(d[k] for k in ('T','C','N'))
    G,W,V=arrays;counts=np.zeros(len(C),dtype=int)
    for j,(site,slot) in enumerate(indices):
        i=T[j];k=vehicle[j];c=C[site];t=q[slot];amount=need[j,site]
        values[f'X[{d["start"][c]},{i},{k}]']=1;values[f'X[{i},{d["finish"][c]},{k}]']=1;values[f'B[{i}]']=soc[j,site]
        values[f'Y[{i},{c}]']=1;values[f'tau[{i},{c}]']=t-base[j,site];counts[site]+=1
        W[j,site,slot]=1;G[j,site,slot]=amount
        V[j,site,slot:np.searchsorted(q,t+amount/d['sigma'][k]-1e-7,'left')]=1
    for l,c in enumerate(C):
        cap=int(np.max(V[:,l,:].sum(axis=0),initial=0));values[f'A[{c}]']=cap;values[f'Z[{c}]']=int(cap>0)
    return values,arrays


def compact(d,normal,points):
    T,C,N=(d[k] for k in ('T','C','N'));values={k:float(v) for k,v in normal.items() if v!=0 and not k.startswith('G[')}
    for name,a in zip(('G','W','V'),points):
        for i,c,n in zip(*np.nonzero(a)):values[f'{name}[{T[i]},{N[n]},{C[c]}]']=float(a[i,c,n])
    return dict(encoding='default_zero_named_v1',zero_default=0,nonzero_values=values)


def check(data,candidate,core,grid):
    try:
        d=data['model_data'];T,C,N=(d[k] for k in ('T','C','N'));ids,sites,periods=({x:j for j,x in enumerate(keys)} for keys in (T,C,list(map(str,N))))
        val=candidate['decision_values']
        if val['encoding']!='default_zero_named_v1' or val['zero_default']!=0:raise ValueError('Unexpected charging coordinate representation')
        with grid.static_model(data,core) as static:
            normal={v.VarName:0. for v in static.getVars() if not v.VarName.startswith('G[')}
            shape=(len(T),len(C),len(N));G,W,V=(np.zeros(shape) for _ in range(3));family={'G':G,'W':W,'V':V}
            for k,v in val['nonzero_values'].items():
                if type(v) not in (int,float) or not math.isfinite(v):raise ValueError('Invalid charging coordinate')
                name,sep,index=k.partition('[')
                if name in family and sep and index.endswith(']'):
                    i,n,c=index[:-1].split(',');family[name][ids[i],sites[c],periods[n]]=v
                elif k in normal:normal[k]=v
                else:raise ValueError('Unknown charging coordinate '+k)
            report=grid.source_residuals(d,normal,(G,W,V),static)
            if 'objective_value' in candidate:
                cost=float(candidate['objective_value'])
                if not math.isfinite(cost) or abs(cost-report['objective_recomputed'])>1e-4:raise ValueError('Incorrect published bus-system cost')
            return report
    except (ValueError,IndexError,KeyError,TypeError,OverflowError) as ex:return dict(passed=False,violation=str(ex))


def solve(data,archive,core,grid,neighbour,budget):
    import gurobipy as gp
    started=time.monotonic();d=data['model_data'];T,C,N=(d[k] for k in ('T','C','N'));I,J,S=len(T),len(C),len(N)
    vehicle,q,qn,base,end,soc,need,eligible=options(d);row,site,slot=np.nonzero(eligible);count=len(row)
    new=data['depot_catalogue']['new_depots'];example=np.array([C.index(new[i%len(new)]) for i in range(I)])
    loads=np.bincount(example,minlength=J)
    if any(loads[j]+1>d['charger_capacity'][c] for j,c in enumerate(C)):raise ValueError('No spare plug for arbitrary single-duty reassignment')
    with grid.static_model(data,core) as static:
        normal={v.VarName:0. for v in static.getVars()};raw={**archive,'variables':{**normal,**archive['variables']}}
        warm,arrays=neighbour.projected_archive(data,raw,static);inc=grid.source_residuals(d,warm,arrays,static)
        if not inc['passed']:raise ValueError(inc)
        del arrays
        lower=neighbour.global_bound(data,static,warm,min(16.,max(.1,budget-(time.monotonic()-started))))
        old,old_values,old_arrays=neighbour.fixed_duties(data,raw,static,warm,min(60.,max(.1,budget-(time.monotonic()-started))),False)
        best=compact(d,old_values,old_arrays);best_score=old['feasible_objective'];del old_arrays
        # One duty per trip is a physically valid alternative under the source's
        # fleet purchase decision. An assignment capacity bounds total plugs even
        # if every charge overlaps. This restricted LP has a bipartite integral
        # matrix; its expanded solution is independently checked under actual
        # time-dependent occupancy and the complete unrestricted source model.
        costs=np.array([[d['p'][str(n)][c] for n in N] for c in C])
        fixed=np.array([[d['l'][k]+d['Omega']+sum(d['h'][k].values())*(d['d'][i]+d['t_start'][i][c]+d['t_end'][i][c])+d['r2'][c] for c in C] for i,k in zip(T,vehicle)])
        with gp.Env(empty=True) as env:
            env.setParam('OutputFlag',0);env.start()
            with gp.Model('multi_terminal_bus_duties',env=env) as m:
                m.Params.Threads=2;m.Params.Method=1;m.Params.TimeLimit=max(.01,budget-(time.monotonic()-started)-5)
                X=m.addMVar(count,lb=0,ub=1,obj=fixed[row,site]+need[row,site]*costs[site,slot],name='terminal_tariff_slot')
                columns=np.arange(count);one=np.ones(count)
                m.addMConstr(sparse.csr_matrix((one,(row,columns)),shape=(I,count)),X,'=',np.ones(I))
                m.addMConstr(sparse.csr_matrix((one,(site,columns)),shape=(J,count)),X,'<',np.array([d['charger_capacity'][c] for c in C]))
                m.optimize()
                if not m.SolCount:raise RuntimeError('No feasible depot assignment from the full start catalogue')
                x=X.X
                if np.max(abs(x-np.rint(x)))>1e-6:raise ValueError('A fractional terminal assignment needs a basic solution')
                pick=np.flatnonzero(x>.5);order=np.argsort(row[pick]);pick=pick[order]
                if len(pick)!=I or not np.array_equal(row[pick],np.arange(I)):raise ValueError('Incomplete bus dispatch')
                native=dict(variables=m.NumVars,constraints=m.NumConstrs);seconds=m.Runtime;status=m.Status
        arr=(np.zeros(eligible.shape),np.zeros(eligible.shape,dtype=np.int8),np.zeros(eligible.shape,dtype=np.int8))
        ns,ar=schedule(d,core,static,list(zip(site[pick],slot[pick])),normal,arr)
        trial=grid.source_residuals(d,ns,ar,static)
        if not trial['passed']:raise ValueError(trial)
        if trial['objective_recomputed']<best_score:best=compact(d,ns,ar);best_score=trial['objective_recomputed']
        del ar,arr
        # The source has three original coordinates for each trip, station and
        # tariff interval. Its long family (20) includes every eligible start
        # against every subsequent occupancy period and both vehicle types.
        later=int(np.sum((qn[None,None,:]>=base[:,:,None])*(S-np.arange(S))[None,None,:]))
        source=dict(variables=static.NumVars-I*J+3*I*J*S,constraints=static.NumConstrs+3*I*J+I*S+I+I*J*S+J*S+len(d['K'])*later)
    check_result=check(data,dict(decision_values=best,objective_value=best_score),core,grid)
    if not check_result['passed']:raise ValueError(check_result)
    lb=lower['global_lower_bound']
    return dict(status='feasible_not_proven_optimal',objective_value=best_score,best_bound=lb,native_status=status,
                native_seconds=seconds+old['native_seconds']+lower['native_seconds'],certified_relative_gap=max(0,best_score-lb)/max(1,abs(best_score)),
                decision_values=best,validation=check_result,solver_metadata=dict(actual_counts=native,source_model=source,reachable_single_duty_starts=count,
                conditional_duty_master=old,unrestricted_route_lower_bound=lower,singleton_return_validation=trial,
                native_scope='Each column chooses one trip, physical terminal and admissible positive-energy charge time. The single-duty assignment LP and archived vehicle-duty MIP optimize on the same charging network. The better full-model feasible schedule is reported.'))

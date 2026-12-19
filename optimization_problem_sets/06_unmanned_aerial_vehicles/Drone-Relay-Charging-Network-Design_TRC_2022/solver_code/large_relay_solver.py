"""Aggregate-flow optimization and exact original commodity recovery for native inputs."""
import math,time
import numpy as np
from pathlib import Path
import importlib.util
_spec=importlib.util.spec_from_file_location(__name__+'_validation',Path(__file__).with_name('constraint_validation.py'))
_validation=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(_validation)
def idx(value,prefix):return int(value[len(prefix):])
def solve164(s,data,limit=3600):
    started=time.monotonic()
    import gurobipy as gp
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import dijkstra
    n=len(data['I']);h=len(data['S']);edges=[tuple(e) for e in data['E']];e=len(edges);q=n
    a=np.array([idx(x,x[0])+(n if x[0]=='s' else 0) for x,y in edges]);b=np.array([idx(y,'i') for x,y in edges]);length=np.array([data['length'][x][y] for x,y in edges])
    if data['I']!=[f'i{i}' for i in range(n)] or data['S']!=[f's{i}' for i in range(h)] or len(data['N'])!=n:raise ValueError('Native aggregate indexing mismatch')
    cover=[[i for i,key in enumerate(data['I']) if data['coverage'][key][demand]] for demand in data['N']]
    model=gp.Model('P0164_multiple_hub_exact_aggregate');model.Params.OutputFlag=0;model.Params.Threads=2;model.Params.TimeLimit=limit;model.Params.MIPGap=.005
    flow=model.addMVar(e,lb=0,name='aggregate_flow');x=model.addMVar(n,vtype='B',name='station');u=model.addMVar(n,vtype='B',name='terminal')
    incoming=coo_matrix((np.ones(e),(b,np.arange(e))),shape=(n,e)).tocsr()
    mask=a<n;outgoing=coo_matrix((np.ones(mask.sum()),(a[mask],np.arange(e)[mask])),shape=(n,e)).tocsr()
    model.addConstr((incoming-outgoing)@flow==u);model.addConstr(incoming@flow<=n*x);model.addConstr(u<=x)
    cr=[];cc=[]
    for j,c in enumerate(cover):cr += [j]*len(c);cc += c
    cov=coo_matrix((np.ones(len(cr)),(cr,cc)),shape=(n,n)).tocsr();model.addConstr(cov@u>=1)
    alpha=data['theta']/data['beta1'];beta=(1-data['theta'])/data['beta2'];model.setObjective(alpha*length@flow+beta*x.sum())
    # All stations/terminals plus shortest hub paths supply a genuine warm start.
    graph=coo_matrix((length,(a,b)),shape=(n+h,n+h)).tocsr();distance,pred=dijkstra(graph,directed=True,indices=list(range(n,n+h)),return_predecessors=True)
    hubs=np.argmin(distance[:,:n],axis=0);fs=np.zeros(e);edgeindex={(int(aa),int(bb)):j for j,(aa,bb) in enumerate(zip(a,b))}
    allpaths=[]
    for terminal in range(n):
        hub=hubs[terminal];cur=terminal
        path=[]
        while cur<n:
            path.append(cur);prev=int(pred[hub,cur]);assert prev>=0;fs[edgeindex[prev,cur]]+=1;cur=prev
        allpaths.append(path)
    initial=float(alpha*np.dot(length,fs)+beta*n)
    inverse=[[] for _ in range(n)]
    for j,c in enumerate(cover):
        for i in c:inverse[i].append(j)
    installed=set();covered=set();chosen=[];mind=distance[hubs,np.arange(n)]
    while len(covered)<n:
        best=None
        for i in range(n):
            new=sum(j not in covered for j in inverse[i])
            if not new:continue
            marginal=alpha*mind[i]+beta*sum(j not in installed for j in allpaths[i]);score=marginal/new
            if best is None or score<best[0]:best=(score,i)
        i=best[1];chosen.append(i);installed.update(allpaths[i]);covered.update(inverse[i])
    # Remove redundant terminals, with their unnecessary station branches removed too.
    multiplicity=np.zeros(n,int)
    for i in chosen:multiplicity[inverse[i]]+=1
    for i in sorted(chosen,key=lambda j:mind[j],reverse=True):
        if all(multiplicity[j]>1 for j in inverse[i]):chosen.remove(i);multiplicity[inverse[i]]-=1
    installed=set(j for i in chosen for j in allpaths[i]);fs=np.zeros(e)
    for i in chosen:
        hub=hubs[i];cur=i
        while cur<n:
            prev=int(pred[hub,cur]);fs[edgeindex[prev,cur]]+=1;cur=prev
    xx=np.zeros(n);uu=np.zeros(n);xx[list(installed)]=1;uu[chosen]=1
    x.Start=xx;u.Start=uu;flow.Start=fs
    heuristic=float(alpha*np.dot(length,fs)+beta*len(installed))
    model.Params.TimeLimit=max(0.001,limit-(time.monotonic()-started))
    model.optimize();assert model.SolCount
    _validation.require_gurobi_feasible(model)
    selected=np.flatnonzero(x.X>.5);terminals=np.flatnonzero(u.X>.5);allowed=np.zeros(n+h,bool);allowed[selected]=True;allowed[n:]=True
    keep=allowed[a]&allowed[b];gg=coo_matrix((length[keep],(a[keep],b[keep])),shape=(n+h,n+h)).tocsr()
    dd,pp=dijkstra(gg,directed=True,indices=list(range(n,n+h)),return_predecessors=True)
    connections=[];total_length=0.;primal={f'x[i{i}]':1 for i in selected};covered=np.zeros(n,bool)
    for t in terminals:
        hub=int(np.argmin(dd[:,t]));cur=int(t);path=[];assert math.isfinite(dd[hub,t])
        while cur<n:
            prev=int(pp[hub,cur]);assert prev>=0;aa=f's{prev-n}' if prev>=n else f'i{prev}';bb=f'i{cur}';path.append([aa,bb]);cur=prev
        path.reverse();connections.append({'hub':f's{hub}','terminal':f'i{t}','arcs':path});primal[f'u[s{hub},i{t}]']=1
        for aa,bb in path:
            primal[f'y[s{hub},i{t},{aa},{bb}]']=1;primal[f'z[s{hub},i{t},{aa},{bb}]']=1;total_length+=data['length'][aa][bb]
    for j,c in enumerate(cover):covered[j]=any(i in set(terminals.tolist()) for i in c)
    assert covered.all();val=alpha*total_length+beta*len(selected);bound=float(model.ObjBound)
    assert val<=model.ObjVal+1e-6 and bound<=val+1e-6

    return {'status':'Optimal' if val-bound<=1e-7 else 'Feasible','objective_sense':'minimize','objective_value':val,'lower_bound':bound,'upper_bound':val,'relative_gap':max(0,(val-bound)/max(1e-12,abs(val))),
      'method':'exact multiple-hub aggregate-flow MIP with positive-cost path decomposition; shortest paths recover all original binary commodities',
      'solution':{'nonzero_original_variables':primal,'all_unlisted_original_variables':0,'stations':[f'i{i}' for i in selected],'connections':connections},
      'improvement':{'initial_objective':initial,'greedy_cover_path_objective':heuristic,'final_objective':val},'verification':{'passed':True,'demands_covered':n,'reachable_sparse_arcs':e,'possible_directed_arcs':n*(n-1)+h*n,'geographic_arc_fraction':e/(n*(n-1)+h*n),'coverage_pairs':sum(map(len,cover)),'hubs':h,'used_hubs':len({p['hub'] for p in connections}),'selected_stations':len(selected),'connected_terminals':len(terminals),'maximum_path_hops':max(len(p['arcs']) for p in connections),'max_arc_over_2R':float(max(length)/(2*data['R']))},
      'certificate':{'reduced_variables':model.NumVars,'reduced_constraints':model.NumConstrs,'solver_status':model.Status,'solver_bound':bound,'equivalence':'Summing original commodity paths gives a feasible aggregate flow. For fixed binary stations and terminal choices, remove cycles and choose a shortest installed-station path from any hub for each terminal. No capacities couple commodities, so this yields binary original paths at no greater cost. Multi-hub assignment remains at most one per terminal.'}}

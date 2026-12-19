"""Exact connected-forest optimization for a clique and its peripheral vertex."""
import math
import numpy as np


def clique_graph(rng,n,cut_degree=None):
    vertices=list(range(n));rng.shuffle(vertices);clique=vertices[:-1];leaf=vertices[-1]
    if len(clique)<3:raise ValueError("Need at least three clique vertices")
    k=rng.randint(1,min(len(clique)-2,12)) if cut_degree is None else cut_degree
    neighbors=rng.sample(clique,k);colors=[f'color{i}' for i in range(n-1)]
    sets={c:[i] for c,i in zip(colors,clique)};sets[rng.choice(colors)].append(leaf)
    data=dict(V=sorted(vertices),C=colors,V_by_color=sets,complete_core=clique,peripheral=leaf,peripheral_neighbors=neighbors,
              graph_encoding='clique_with_peripheral_vertex',t_rule='ordinary edge connectivity of each induced subgraph; zero on an empty, singleton or disconnected subgraph')
    return data,dict(alpha=clique,beta=[leaf],gamma=list(zip(clique,clique[1:]))),dict(
        witness_cut_edges=k,selected_induced_edge_connectivity=n-2,distinct_colors_on_selected_side=n-1,forest_edges=n-2)


def graph_arrays(d):
    q=d['complete_core'];c=len(q);leaf=d['peripheral'];t=d['peripheral_neighbors'];colors=d['V_by_color']
    if not (set(q)|{leaf}==set(d['V']) and leaf not in q and len(set(q))==c and set(t)<=set(q) and len(set(t))==len(t) and 1<=len(t)<c-1):raise ValueError("Invalid compact clique/peripheral graph")
    if set(d['C'])!=set(colors) or any(len(set(q)&set(v))!=1 for v in colors.values()) or set.union(*(set(v) for v in colors.values()))!=set(d['V']):raise ValueError("Unsupported color classes")
    if len(d['C'])!=c or sorted(i for v in colors.values() for i in v)!=sorted(d['V']):raise ValueError("The generated color classes must partition the vertices")
    a,b=np.triu_indices(c,1);ix={v:i for i,v in enumerate(q)}
    return np.r_[a,[ix[v] for v in t]].astype(np.int32),np.r_[b,np.full(len(t),c)].astype(np.int32)


def coords(d,a,b):
    for v in d['V']:yield f'alpha[{v}]'
    for v in d['V']:yield f'beta[{v}]'
    name=d['complete_core']+[d['peripheral']]
    for i,j in zip(a,b):yield f'gamma[{name[i]},{name[j]}]'


def assess_graph(d,candidate):
    try:
        a,b=graph_arrays(d);q=d['complete_core'];c=len(q);leaf=d['peripheral'];z=candidate['decision_values']
        if len(z)!=len(a)+2*(c+1):raise ValueError('Wrong graph-decision vector length')
        def integer(v):
            if type(v) not in (bool,float,int) or not math.isfinite(v) or min(abs(v),abs(v-1))>1e-6:raise ValueError('Nonbinary graph decision')
            return int(v>.5)
        selected={v for v in d['V'] if integer(z[f'alpha[{v}]'])}
        boundary={v for v in d['V'] if integer(z[f'beta[{v}]'])}
        p=len(set(q)&selected);k=len(d['peripheral_neighbors']);in_leaf=leaf in selected
        touched=sum(v in selected for v in d['peripheral_neighbors'])
        cut=p*(c-p)+(k-touched if in_leaf else touched)
        connectivity=0 if len(selected)<=1 else min(p,touched) if in_leaf and touched else 0 if in_leaf else p-1
        # For a clique joined to an extra vertex, its edge-connectivity equals
        # the extra vertex's degree (possibly zero), which is at most p.
        if connectivity<=cut:raise ValueError('The selected vertex set violates its induced-connectivity no-good row')
        adj_boundary=set(q)-selected if p else set()
        if in_leaf:adj_boundary.update(set(d['peripheral_neighbors'])-selected)
        if not in_leaf and touched:adj_boundary.add(leaf)
        if not boundary or boundary!=adj_boundary:raise ValueError('Incorrect colored boundary')
        if any(len(selected.intersection(v))>1 or boundary.intersection(v) and not selected.intersection(v) for v in d['V_by_color'].values()):raise ValueError('Color restriction')
        parent=list(range(c+1))
        def root(i):
            while parent[i]!=i:
                parent[i]=parent[parent[i]];i=parent[i]
            return i
        names=q+[leaf];forest=0
        for i,j in zip(a,b):
            u,v=names[i],names[j]
            f=integer(z[f'gamma[{u},{v}]'])
            if f:
                if (u in selected)!=(v in selected):raise ValueError('Tree edge crosses the two parts')
                x,y=root(i),root(j)
                if x==y:raise ValueError('A selected edge closes a cycle')
                parent[x]=y;forest+=1
        if forest!=c-1:raise ValueError('Incorrect spanning forest size')
        value=candidate.get('objective_value',cut)
        if not math.isfinite(value) or abs(value-cut)>1e-5:raise ValueError('Boundary objective mismatch')
        return dict(passed=True,forest_edges=forest,cut_edges=cut,induced_edge_connectivity=connectivity,original_decision_variables=2*(c+1)+len(a),checked_forest_acyclic=True)
    except (KeyError,ValueError,TypeError,IndexError,ArithmeticError) as ex:return dict(passed=False,violation=str(ex))


def check_submission(d,candidate,ctx):
    from field_alignment import align_variable_values
    a,b=graph_arrays(d);source=next((s for s in ('decision_values','variables','variable_values') if s in candidate),'decision_values');v=candidate.get(source)
    if not (isinstance(v,dict) and len(v)==len(a)+2*len(d['V']) and not ctx['name_map'].get('variables') and all(n in v for n in coords(d,a,b))):
        names=list(coords(d,a,b));aligned=align_variable_values(ctx,names,v,source);v=aligned if isinstance(aligned,dict) else dict(zip(names,aligned,strict=True))
    result=assess_graph(d,dict(candidate,decision_values=v))
    if result["passed"] and ctx["export_values"]:ctx["exported_values"]=v
    return result


def optimize_graph(d,left,mem):
    import gurobipy as gp
    from gurobipy import GRB
    from scipy import sparse
    a,b=graph_arrays(d);e=len(a);q=d['complete_core'];c=len(q);k=len(d['peripheral_neighbors']);m=c*(c-1)//2
    # Every strict nonempty split of the clique crosses p(c-p)>=c-1
    # core edges. Its induced connectivity is <=p-1 without the peripheral
    # and <=k<c-1 with it. The full graph has an empty beta. Thus the clique
    # is the sole alpha feasible under original no-goods, and its score is k.
    edges=np.arange(e,dtype=np.int32);rows=np.arange(c+1,dtype=np.int32)
    incidence=sparse.coo_matrix((np.r_[np.ones(e),-np.ones(e)],(np.r_[a,b],np.tile(edges,2))),shape=(c+1,e)).tocsr()
    eye=sparse.eye(e,format='csr');capacity=-(c-1)*eye
    matrix=sparse.bmat([[sparse.csr_matrix(np.ones((1,e))),sparse.csr_matrix((1,e))],[None,incidence],[capacity,eye],[capacity,-eye]],format='csc')
    rhs=np.r_[c-1,c-1,-np.ones(c-1),0.,np.zeros(2*e)];sense=np.r_[np.full(c+2,b'='),np.full(2*e,b'<')]
    # Spanning-tree edges in a root star: root sends one unit to each other
    # clique vertex. The signed flow formulation represents both orientations.
    start=np.zeros(2*e);start[:c-1]=1;start[e:e+c-1]=1
    lb=np.r_[np.zeros(e),np.full(e,1-c)];ub=np.r_[np.ones(m),np.zeros(k),np.full(e,c-1)]
    del incidence,eye,capacity
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',mem());env.start()
        with gp.loadModel(env=env,numvars=2*e,numconstrs=len(rhs),vtype=np.r_[np.full(e,b'B'),np.full(e,b'C')],rhs=rhs,sense=sense,lb=lb,ub=ub,
                          constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            model.ModelSense=GRB.MAXIMIZE;model.ObjCon=k;x=gp.MVar.fromlist(model.getVars());x.Start=start
            model.Params.SolutionLimit=1;model.Params.TimeLimit=max(.01,left()-30)
            def witness(native,where):
                if where==GRB.Callback.MIPSOL and abs(native.cbGet(GRB.Callback.MIPSOL_OBJ)-k)<1e-6:native.terminate()
            model.optimize(witness)
            if not model.SolCount or abs(model.ObjVal-k)>1e-6:raise ValueError('The native connected-forest model did not return a globally certified forest')
            point=np.rint(x[:e].X).astype(np.int8)
            result=dict(status='optimal',objective_value=model.ObjVal,best_bound=k,mip_gap=0,native_status=model.Status,runtime_seconds=model.Runtime,
                         solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),original_graph_decisions=e+2*(c+1)),
                         certificate='Every proper split of the clique violates the original edge-connectivity no-good. The remaining feasible clique has boundary score equal to the number of peripheral edges.')
    names=q+[d['peripheral']];o=d['peripheral'];z={f'alpha[{v}]':int(v!=o) for v in d['V']};z.update({f'beta[{v}]':int(v==o) for v in d['V']})
    z.update((f'gamma[{names[i]},{names[j]}]',int(v)) for i,j,v in zip(a,b,point,strict=True));result['decision_values']=z
    result['validation']=assess_graph(d,result)
    if not result['validation']['passed']:raise ValueError(str(result['validation']))
    return result

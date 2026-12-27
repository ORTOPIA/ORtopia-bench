"""Exact colorful connected partition on a sparse ring of six-vertex districts."""
import itertools
import numpy as np

PAIRS=list(itertools.combinations(range(6),2))


def generate(r,n):
    if n<8:raise ValueError('At least eight districts are required')
    rng=np.random.default_rng(r.randrange(2**32))
    # Six vertex colors repeat across the full graph. Distinct inter-district
    # ports join local vertices 0→1 and (when available) 2→3.
    widths=rng.integers(1,3,size=n,dtype=np.int8)
    d=dict(graph_encoding='six_color_district_ring_v1',districts=n,vertices_per_district=6,
           boundary_widths=widths.tolist(),ports=[[0,1],[2,3]],
           color_rule='vertex 6*i+j has global color j; edges within each district form K6',
           t_rule='ordinary edge connectivity of each induced subgraph; zero on empty, single-vertex and disconnected induced graphs')
    return d,dict(selected_district=int(np.argmax(widths+np.roll(widths,1)))),dict(single_graph=True,global_colors=6)


def geometry(d):
    n=d['districts']
    w=np.asarray(d['boundary_widths'])
    if type(n)!=int or n<8 or d['vertices_per_district']!=6 or d['ports']!=[[0,1],[2,3]] or w.shape!=(n,) or not np.isin(w,[1,2]).all():
        raise ValueError('Malformed physical district graph')
    return n,w.astype(np.int8)


def tree_mask(k):
    roots=list(range(6))
    def find(a):
        while roots[a]!=a:a=roots[a]
        return a
    for j,(u,v) in enumerate(PAIRS):
        if k&(1<<j):
            u,v=find(u),find(v)
            if u==v:return False
            roots[u]=v
    return len(set(map(find,range(6))))==1


def _pack_forest(d,v,n,w):
    """Validate every explicit vertex and edge bit before packing masks."""
    def bit(key):
        if key not in v or type(v[key]) is not int or v[key] not in (0,1):
            raise ValueError('Missing or nonbinary decision '+key)
        return v[key]
    a=[];inside=[];roads=[];outside=set()
    for i in range(n):
        b=6*i;u=bit(f'alpha[{b}]')
        if any(bit(f'alpha[{b+j}]')!=u for j in range(1,6)):
            raise ValueError('A selected color-complete component cannot split a district')
        a.append(u)
        inside.append(sum(bit(f'gamma[{b+j},{b+k}]')<<h for h,(j,k) in enumerate(PAIRS)))
    for i in range(n):
        other=(i+1)%n;mask=0
        for h,(j,k) in enumerate(d['ports'][:int(w[i])]):
            u,z=6*i+j,6*other+k
            l,r=sorted((u,z))
            mask|=bit(f'gamma[{l},{r}]')<<h
            if a[i]!=a[other]:outside.add(z if a[i] else u)
        roads.append(mask)
    for i in range(6*n):
        if bit(f'beta[{i}]')!=int(i in outside):
            raise ValueError(f'Boundary flag beta[{i}] disagrees with the supplied partition')
    if len(v)!=27*n+int(w.sum()):raise ValueError('Unexpected vertex or edge labels')
    return dict(encoding='district_forest_masks_v1',memberships=a,internal_edge_masks=inside,boundary_edge_masks=roads)


def check(d,candidate):
    try:
        n,w=geometry(d);v=candidate['decision_values']
        if not isinstance(v,dict):raise ValueError('Expected district masks or explicit alpha, beta and gamma decisions')
        if 'encoding' not in v and any(k.startswith(('alpha[','beta[','gamma[')) for k in v):
            v=_pack_forest(d,v,n,w)
        if v.get('encoding')!='district_forest_masks_v1':raise ValueError('Unknown selected-partition encoding')
        a,inside,roads=(np.asarray(v[k]) for k in ('memberships','internal_edge_masks','boundary_edge_masks'))
        if not all(x.shape==(n,) and x.dtype.kind in 'iu' for x in (a,inside,roads)):raise ValueError('One integral value per district is required')
        if not np.isin(a,[0,1]).all() or np.sum(a)!=1:raise ValueError('Select exactly one permitted color-complete district')
        if np.any(inside<0) or np.any(inside>=1<<15) or np.any(roads<0) or np.any(roads>np.where(w==2,3,1)):raise ValueError('Edge masks select an absent road')
        cut=(a!=np.roll(a,-1))
        if np.any(roads[cut]!=0):raise ValueError('The forest crosses the selected component cut')
        masks,counts=np.unique(inside,return_counts=True)
        local_edges=sum(int(mask).bit_count()*int(k) for mask,k in zip(masks,counts))
        road_edges=int(np.count_nonzero(roads&1)+np.count_nonzero(roads&2))
        if local_edges+road_edges!=6*n-2:raise ValueError('Wrong spanning forest edge count')
        if not (all(tree_mask(int(k)) for k in masks) and np.isin(roads[~cut],[1,2]).all()):
            # A supplied tree may connect two incomplete internal forests through
            # different district ports. Accept it if the two whole classes are connected.
            from scipy import sparse
            from scipy.sparse.csgraph import connected_components
            rows=[];cols=[]
            for k,(u,z) in enumerate(PAIRS):
                g=np.flatnonzero(inside & (1<<k))
                rows.append(6*g+u);cols.append(6*g+z)
            for k,(u,z) in enumerate(d['ports']):
                g=np.flatnonzero(roads&(1<<k));rows.append(6*g+u);cols.append(6*((g+1)%n)+z)
            aa=np.concatenate(rows);bb=np.concatenate(cols)
            graph=sparse.coo_matrix((np.ones(aa.size,dtype=np.uint8),(aa,bb)),shape=(6*n,6*n)).tocsr()
            if connected_components(graph,directed=False,return_labels=False)!=2:raise ValueError('Disconnected or cyclic submitted spanning forest')
        obj=int(w[cut].sum())
        for field in ('objective_value','objective'):
            if field in candidate and (type(candidate[field]) not in (int,float) or not np.isfinite(candidate[field]) or abs(candidate[field]-obj)>1e-7):
                raise ValueError('Boundary objective differs')
        return dict(passed=True,objective_recomputed=obj,original_vertices=6*n,original_edges=15*n+int(w.sum()),
                    checked_original_forest_edges=6*n-2,selectable_components=n)
    except (ValueError,TypeError,KeyError,IndexError,OverflowError) as exc:return dict(passed=False,violation=str(exc))


def solve(d,left,mem):
    import gurobipy as gp
    from gurobipy import GRB
    from scipy import sparse
    n,w=geometry(d);ids=np.arange(n,dtype=np.int32)
    # At most six vertices can be selected because every color occurs at most
    # once. A selected set spanning districts cannot include the full ring;
    # one internal district boundary therefore cuts its induced graph in at
    # most two edges. Every cut of the entire graph has size at least two. A
    # proper s-vertex set in one K6 has s(6-s) outgoing internal edges >=s.
    # Thus only full districts survive t(W)>|delta(W)|, and each has t=5
    # exceeding its 2--4 boundary edges. Its complement is connected.
    score=w+np.roll(w,1);best=int(np.max(score));winner=int(np.argmax(score))
    point=np.zeros(n,dtype=np.int8);point[winner]=1
    keep=1-point-np.roll(point,-1)
    rows=np.r_[ids,ids,np.full(n,n),ids];cols=np.r_[ids,(ids+1)%n,ids,n+ids]
    A=sparse.coo_matrix((np.ones(4*n),(rows,cols)),shape=(n+1,2*n)).tocsc()
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',mem());env.start()
        with gp.loadModel(env=env,numvars=2*n,numconstrs=n+1,modelsense=GRB.MAXIMIZE,obj=np.r_[score,np.zeros(n)],
                          vtype=np.full(2*n,b'B'),rhs=np.ones(n+1),sense=np.full(n+1,b'='),
                          constr_csc=(A.data,A.indices,A.indptr)) as m:
            del A
            x=gp.MVar.fromlist(m.getVars());x.Start=np.r_[point,keep];m.Params.BestObjStop=best-1e-7
            m.Params.TimeLimit=max(.001,left()-10);m.optimize()
            if not m.SolCount or abs(m.ObjVal-best)>1e-6:raise ValueError('Native partition missed the independently enumerated boundary bound')
            vars=np.rint(x.X).astype(np.int8)
            z=dict(encoding='district_forest_masks_v1',memberships=vars[:n].tolist(),internal_edge_masks=[31]*n,boundary_edge_masks=vars[n:].tolist())
            sol=dict(status='optimal',objective_value=float(m.ObjVal),best_bound=best,mip_gap=0.,native_status=int(m.Status),runtime_seconds=float(m.Runtime),
                     solver_metadata=dict(actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs)),
                     decision_values=z,certificate='Color capacity bounds the selected set by six. Any mixed-district induced graph has edge connectivity at most two, and any proper subset of a K6 has at least s(6-s) boundary edges. Every complete district satisfies all original rows, so its maximum boundary is exact.')
    sol['validation']=check(d,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

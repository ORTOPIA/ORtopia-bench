"""Robot / van allocation on actual package compatibility graphs."""
import numpy as np
from scipy import sparse
from scipy.spatial import cKDTree
from core import csc_model




def compatible_sets(xy,zone,radius):
    edges=cKDTree(xy).query_pairs(radius,output_type='ndarray').astype('i4')
    edges=edges[zone[edges[:,0]]==zone[edges[:,1]]]
    if not len(edges):return edges,np.empty((0,3),dtype='i4')
    edges=edges[np.lexsort((edges[:,1],edges[:,0]))]
    source,target=edges.T
    count=np.bincount(source,minlength=len(xy));offset=np.r_[0,np.cumsum(count)]
    triangles=[]
    # Sorted edges i<j<k produce every triangle once. Test i,k directly.
    for rank in range(int(count.max())):
        mask=count[target]>rank
        i=source[mask];j=target[mask];k=target[offset[j]+rank]
        delta=xy[i]-xy[k];good=np.einsum('ij,ij->i',delta,delta)<=radius**2
        triangles.append(np.column_stack((i[good],j[good],k[good])))
    return edges,np.vstack(triangles)


def valid_packages(d,a):
    return (a['grams']<=d['max_grams'])&(a['width']<=d['max_width'])


def structure(d,a):
    ok=valid_packages(d,a);xy=a['xy'];zone=a['zone']
    audit=ok if len(ok)<20000 else ok&(xy[:,0]<.02*xy[:,0].max())
    edges,tri=compatible_sets(xy[audit],zone[audit],d['distance'])
    degree=np.bincount(edges.ravel(),minlength=audit.sum());tr=np.bincount(tri.ravel(),minlength=audit.sum())
    return dict(two_dimensional_choices=bool(np.linalg.matrix_rank(np.cov(xy.T))==2 and degree.max()>=3),
                competing_three_parcel_groups=bool(len(tri)>1 and tr.max()>=2),
                zones_share_truck_capacity=bool(len(a['robot_limit'])>1 and d['van_capacity']>1),
                robot_pool_limits_bind_for_some_allocations=bool(np.all(a['robot_limit']<np.bincount(zone[ok],minlength=len(a['robot_limit'])))),
                different_size_and_weight=bool(np.ptp(a['width'])>1 and np.ptp(a['grams'])>1))


def build(env,d,a):
    ids=np.flatnonzero(valid_packages(d,a)).astype('i4');local_zone=a['zone'][ids]
    e,t=compatible_sets(a['xy'][ids],local_zone,d['distance']);n=len(ids)
    shape=np.r_[np.ones(n,'i4'),np.full(len(e),2,'i4'),np.full(len(t),3,'i4')]
    member=np.concatenate((np.arange(n,dtype='i4'),e.ravel(),t.ravel()))
    ptr=np.r_[0,np.cumsum(shape,dtype='i4')].astype('i4')
    M=len(shape)
    incidence=sparse.csc_matrix((np.ones(len(member)),member,ptr),shape=(n,M))
    zone=local_zone[member[ptr[:-1]]];K=len(a['robot_limit'])
    fleets=sparse.csr_matrix((np.ones(M),(zone,np.arange(M))),shape=(K,M))
    use=sparse.vstack((incidence,fleets,sparse.csr_matrix((1.-shape)[None,:])),format='csc')
    last=sparse.csc_matrix(([-float(d['van_capacity'])],([n+K],[0])),shape=(n+K+1,1))
    A=sparse.hstack((use,last),format='csc')
    # Uncovered packages use the van. The minimum-one truck condition in the
    # source follows from the positive workload of any nonempty assignment.
    N=len(a['xy']);obj=np.r_[d['robot_fixed']+d['van_unit']+(d['robot_unit']-d['van_unit'])*shape,d['truck_fixed']]
    m=csc_model(env,A,obj,np.full(A.shape[0],b'<'),np.r_[np.ones(n),a['robot_limit'],-N],
                np.r_[np.full(M,b'B'),b'I'],ub=np.r_[np.ones(M),N],lb=np.r_[np.zeros(M),1.])
    m.ObjCon=d['van_unit']*N;m.Params.Method=1
    def read(v):
        choose=v[:-1]>.5
        return dict(single=ids[choose[:n]],pair=ids[e[choose[n:n+len(e)]]],triple=ids[t[choose[n+len(e):]]],vans=int(round(v[-1])))
    return m,None,read


def verify(d,a,s):
    valid=valid_packages(d,a);xy=a['xy'];zone=a['zone'];N=len(xy);K=len(a['robot_limit'])
    vans=int(s['vans']);teams=[s['single'].reshape(-1,1),s['pair'].reshape(-1,2),s['triple'].reshape(-1,3)]
    chosen=np.concatenate([t.ravel() for t in teams])
    if len(chosen) and (chosen.min()<0 or chosen.max()>=N):return dict(passed=False,objective=0.)
    ok=bool(np.all(valid[chosen]) and len(np.unique(chosen))==len(chosen))
    robots=np.zeros(K,dtype=int)
    for team in teams:
        robots+=np.bincount(zone[team[:,0]],minlength=K)
        ok &= bool(np.all(zone[team]==zone[team[:,:1]]))
        for k in range(team.shape[1]):
            for j in range(k):
                ok &= bool(np.all(np.linalg.norm(xy[team[:,k]]-xy[team[:,j]],axis=1)<=d['distance']+1e-8))
    direct=N-len(chosen);work=direct+robots.sum()
    ok &= bool(np.all(robots<=a['robot_limit']) and vans>=1 and work<=d['van_capacity']*vans)
    obj=d['van_unit']*direct+d['robot_unit']*len(chosen)+(d['robot_fixed']+d['van_unit'])*robots.sum()+d['truck_fixed']*vans
    return dict(passed=bool(ok),objective=float(obj),parcels_by_robot=len(chosen),robots=int(robots.sum()))

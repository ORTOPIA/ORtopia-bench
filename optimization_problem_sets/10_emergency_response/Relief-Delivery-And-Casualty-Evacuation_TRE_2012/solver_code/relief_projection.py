"""Exact shared-fleet projection for a saturated two-hospital evacuation network."""
import numpy as np


def solve_projected(data,left,mem,helper):
    import gurobipy as gp
    from gurobipy import GRB
    from scipy import sparse
    d,rs,n,goods,p,tt=helper.district_data(data)
    cap=d['capacity_hospital'];total=d['total_supply']['aid']
    if d['vehicle_availability']['v']!=n or min(goods)<=0 or max(goods)>d['vehicle_capacity_U']['v'] or total!=sum(goods):
        raise ValueError('Projection requires exactly one vehicle for each positive regional aid demand')
    if min(p)<=0 or max(p)>d['vehicle_capacity_L']['v'] or sum(p)!=sum(cap.values()):
        raise ValueError('Projection requires positive regional patients and exactly saturated joint capacity')
    order=np.argsort(-(tt[2]-tt[1])/p,kind='stable');hit=np.where(np.cumsum(p[order])==cap['h'])[0]
    if len(hit)!=1 or hit[0]+1>=n:raise ValueError('No exact hospital-capacity price found')
    k=hit[0]+1;gain=(tt[2]-tt[1])/p
    mu=(gain[order[k-1]]+gain[order[k]])/2
    if mu<0:raise ValueError('Negative congestion price')
    preferred=np.zeros(n,dtype=bool);preferred[order[:k]]=True
    lower=float(tt[0].sum()+np.minimum(tt[1]+mu*p,tt[2]).sum()-mu*cap['h'])
    # Native [Y_h,Y_h2,L_h,L_h2]. Every region receives exactly one vehicle:
    # regional positive delivery requires one and the shared fleet holds n.
    # Global hospital balance forces all reverse patient flows to zero.
    I=sparse.eye(n,format='csr');P=sparse.diags(-p,format='csr');ones=sparse.csr_matrix(np.ones((1,n)))
    matrix=sparse.bmat([[I,I,None,None],[P,None,I,None],[None,P,None,I],
                        [None,None,ones,sparse.csr_matrix((1,n))],[None,None,None,ones]],format='csc')
    rhs=np.r_[np.ones(n),np.zeros(2*n),cap['h'],cap['h2']]
    senses=np.r_[np.full(3*n,b'='),np.full(2,b'<')]
    obj=np.r_[tt[1],tt[2],np.zeros(2*n)]
    vtype=np.r_[np.full(2*n,b'B'),np.full(2*n,b'I')]
    start=np.r_[preferred,~preferred,preferred*p,(~preferred)*p]
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',mem());env.start()
        with gp.loadModel(env=env,numvars=4*n,numconstrs=len(rhs),obj=obj,vtype=vtype,
                          rhs=rhs,sense=senses,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            model.ObjCon=float(tt[0].sum())
            values=gp.MVar.fromlist(model.getVars());values.Start=start
            model.Params.BestObjStop=lower+1e-7;model.Params.TimeLimit=max(.01,left()-30)
            model.optimize()
            if not model.SolCount or abs(model.ObjVal-lower)>1e-6:raise ValueError('Native solution missed the independent congestion-price bound')
            point=np.rint(values.X).astype(np.int32).reshape(4,n)
            out=dict(status='optimal',objective_value=float(model.ObjVal),best_bound=lower,mip_gap=0,
                     native_status=int(model.Status),runtime_seconds=float(model.Runtime),
                     solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs)),
                     certificate=dict(hospital_price=float(mu),justification='Every feasible plan has one depot vehicle and exactly one hospital destination per region. Patients sent on that arc equal original regional demand. A uniform capacity price yields a Lagrangian lower bound; the returned complete design attains it.'))
    zero=np.zeros(n,dtype=int).tolist()
    out['decision_values']=dict(encoding='legal_relief_arcs_v1',UZ=[goods.tolist(),zero,zero],
        LZ=[zero,point[2].tolist(),point[3].tolist()],Y=[np.ones(n,dtype=int).tolist(),point[0].tolist(),point[1].tolist()],
        UDEV={'constant':0},LDEV={'constant':0},SUP=float(total))
    out['validation']=helper.assess_relief(data,out)
    if not out['validation']['passed']:raise ValueError(out['validation'])
    return out

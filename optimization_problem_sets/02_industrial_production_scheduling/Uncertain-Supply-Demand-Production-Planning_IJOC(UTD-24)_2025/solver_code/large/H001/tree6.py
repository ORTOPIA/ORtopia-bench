from ties6 import *
goal=jobs['P0006']['best']
leaves=[];winner=None
def branch(mode):
    global goal,winner
    for i,h,e in mode:
        V[i,np.arange(768)//96!=h if e else np.arange(768)//96==h,3]=-1.e40
    C=V[:,:,3]-V[:,:,:3]@p
    opt=C.argmax(1);best=C[idx,opt]
    w=V[idx,opt,:3]
    subgrad=B-w.sum(0)
    I,J=np.nonzero((C>=best[:,None]-0.02)&(np.arange(C.shape[1])!=opt[:,None]))
    S,H=np.unique(I,return_inverse=True)
    from scipy import sparse
    M=sparse.coo_matrix((np.ones(len(I)),(H,np.arange(len(I)))),shape=(len(S),len(I)))
    diff=V[I,J]-V[I,opt[I]]
    res=linprog(-diff[:,3],sparse.vstack((diff[:,:3].T,M)),np.r_[subgrad,np.ones(len(S))],bounds=(0,None),options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10})
    assert res.success
    y=-res.ineqlin.marginals[:3]
    C=V[:,:,3]-V[:,:,:3]@y
    rg=C.max(1).reshape(-1)
    s=V[idx,opt,3].sum()-res.fun
    ub=rg.sum()+B@y
    assert abs(ub-s)<1e-6,(ub,s)
    print(mode,s,flush=True)
    if ub<goal-1e-8:leaves.append((mode,y));return
    X=w.copy()
    mask=np.flatnonzero(res.x>1.e-6)
    l=[]
    for k in mask:
        i=I[k];j=J[k];f=res.x[k]
        X[i]+=diff[k,:3]*f
        if f>=1-1e-8:opt[i]=j
        else:l.append((i,opt[i],j,f))
    for i,j,h,f in l:
        if j//96!=h//96:
            store=V[i].copy()
            for e in (True,False):
                branch(mode+[(int(i),int(j//96),e)])
                V[i]=store
            return
    sel=opt//96
    Z=np.sum(a['yield_rate']*X[:,None,None,:],axis=3)
    high=a['pattern'][sel]
    sol=dict(production=X,high=high,chosen=sel,sales=np.minimum(Z,a['demand']))
    import production6
    ver=production6.verify(d,a,sol)
    print(ver)
    assert ver['passed'] and abs(ver['objective']-ub)<1e-7
    if ver['objective']>goal-1e-8:
        goal=ver['objective'];winner=sol
    leaves.append((mode,y))

if __name__=='__main__':
    branch([])
    assert winner is not None
    np.savez('winner6.npz',**winner)
    Path('tree6.json').write_text(json.dumps([(m,y.tolist())for m,y in leaves]))
    print(len(leaves),goal)

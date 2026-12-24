import math


def optimize(inp,old,left,publish):
    import numpy as np
    from scipy.optimize import linprog,minimize
    from scipy import sparse as sp
    d=inp;b=d['buses'];e=d['branches'];g=d['units']
    N=len(b);E=len(e);G=len(g);ref=d['ref'];f=np.asarray(d['outages'],int);K=len(f)
    assert d['delta_MW']==0 and d['penalty_per_MW_Mvar_or_MVA']==1000 and d['baseMVA']==100
    field=lambda rows,key:np.array([x[key] for x in rows])
    i,j=field(e,'i'),field(e,'j')
    y=1/(field(e,'r')+1j*field(e,'x'));tau=field(e,'tap');tap=tau*np.exp(1j*field(e,'phase'))
    D0=100*(y+.5j*field(e,'bc')).conjugate();D1=D0/tau**2
    A=-100*y.conjugate()/tap;B=-100*y.conjugate()/tap.conjugate()
    lb=field(b,'vmin');ub=field(b,'vmax')
    load=field(b,'p')+1j*field(b,'q')
    scatter=lambda a,b:np.bincount(i,a,N)+np.bincount(j,b,N)
    out=np.bincount(f,minlength=E)/K;w=2-scatter(out,out)
    line=1-field(e,'trans').astype(float);rate=field(e,'normal')
    assert np.array_equal(rate,field(e,'emergency')) and np.all(w>=1)
    loc=field(g,'bus');pglo=field(g,'pmin');pghi=field(g,'pmax');qglo=field(g,'qmin');qghi=field(g,'qmax')
    cap=lambda x:np.bincount(loc,x,N)
    l,u,ql,qu=map(cap,(pglo,pghi,qglo,qghi))
    price=field(g,'cost');intercept=field(g,'intercept').sum()
    assert price.min()>=0 and price.max()<1000
    def merit(order,lo,hi):
        t=cap(lo);pos=np.empty(len(g))
        for k in order:pos[k]=t[loc[k]];t[loc[k]]+=hi[k]-lo[k]
        return pos
    plo=merit(np.argsort(price),pglo,pghi);qlo=merit(range(G),qglo,qghi)
    def calc(z):
        v=z[:N];t=z[N:];V=v*np.exp(1j*t);h=V[i]*V[j].conjugate()
        aa=A*h;bb=B*h.conjugate()
        fa=D1*v[i]**2+aa;fb=D0*v[j]**2+bb
        p=load.real+scatter(fa.real,fb.real);q=load.imag+scatter(fa.imag,fb.imag)
        pg=pglo+np.clip(p[loc]-plo,0,pghi-pglo)
        qg=qglo+np.clip(q[loc]-qlo,0,qghi-qglo)
        rp=p-cap(pg);rq=q-cap(qg)
        # A failed line changes only its two endpoint residuals. Active
        # production is fixed. Each endpoint can reproject reactive output.
        qa=q[i]-fa.imag;qb=q[j]-fb.imag
        ra=rp[i]-fa.real+1j*(qa-np.clip(qa,ql[i],qu[i]))
        rb=rp[j]-fb.real+1j*(qb-np.clip(qb,ql[j],qu[j]))
        sa=np.abs(fa)-rate*(1+line*(v[i]-1));sb=np.abs(fb)-rate*(1+line*(v[j]-1))
        overload=np.maximum(0,np.maximum(sa,sb))
        residual=np.abs(rp)+np.abs(rq)
        base=residual.sum()+overload.sum()
        post=base+out@(np.abs(ra.real)+np.abs(ra.imag)+np.abs(rb.real)+np.abs(rb.imag)-residual[i]-residual[j]-overload)
        cost=price@pg+intercept
        score=cost+1000*(base+post)
        return locals()
    best=math.inf
    def test(z):
        nonlocal best,anchor
        z=z.copy();z[N:]-=z[N+ref]
        if not np.isfinite(z).all() or abs(z[N:]).max()>math.pi:return math.inf
        z[:N]=np.clip(z[:N],lb,ub)
        c=calc(z);score=c['score']
        if score<best-1e-6:
            anchor=z;best=score
            sol={k:c[k].tolist()for k in ('v','t','pg','qg')}
            publish(dict(volt=sol['v'],angle=sol['t'],pg0=sol['pg'],qg0=sol['qg'],
                objective=float(score),gen_cost=float(c['cost']),base_slack_sum=float(c['base']),
                mean_post_slack_sum=float(c['post']),
                status='FEASIBLE',encoding='Shared voltages, reference-normalized angles and active generation. Zero endpoint offsets. Reactive generator outputs reprojected under each outage.'))
        return score
    anchor=np.r_[old['volt'],old['angle']]
    test(anchor)
    cols=np.arange(E);bus=np.arange(N);gen=np.arange(G)
    def incidence(row,col,shape):return sp.csr_matrix((np.ones(len(row)),(row,col)),shape=shape)
    I=incidence(i,cols,(N,E));J=incidence(j,cols,(N,E));H=incidence(loc,gen,(N,G))
    def step(z,radius):
        c=calc(z);v=c['v'];t=c['t'];fa=c['fa'];fb=c['fb'];aa=c['aa'];bb=c['bb']
        def mat(x,y,m):
            return sp.csr_matrix((np.r_[x/v[i],y/v[j],m,-m],(np.tile(cols,4),np.r_[i,j,i+N,j+N])),shape=(E,2*N))
        da=mat(2*fa-aa,aa,1j*aa);db=mat(bb,2*fb-bb,-1j*bb)
        jac=I@da+J@db
        # The subproblem retains nodal L1 penalties, generator limits
        # and linearized thermal constraints. Full AC replay gates acceptance.
        act=(np.maximum(c['sa'],c['sb'])>-np.maximum(10.,rate*.2))
        M=int(act.sum());U=sp.eye(N,format='csr');Y=sp.eye(M,format='csr')
        eq=sp.bmat([[jac.real,-H,None,U,-U,None,None,sp.csr_matrix((N,M))],
                    [jac.imag,None,-H,None,None,U,-U,sp.csr_matrix((N,M))]],format='csr')
        def thermal(flow,deriv,inc):
            direct=flow.conjugate()/np.maximum(abs(flow),1.e-9)
            slope=(sp.diags(direct)@deriv).real-sp.hstack([sp.diags(rate*line)@inc.T,sp.csr_matrix((E,N))])
            return sp.hstack([slope.tocsr()[act],sp.csr_matrix((M,2*G+4*N)),-Y],format='csr')
        lin=sp.vstack([thermal(fa,da,I),thermal(fb,db,J)],format='csr') if M else None
        rhs=np.r_[-c['sa'][act],-c['sb'][act]] if M else None
        weight=np.r_[np.zeros(2*N),price*.001,np.zeros(G),np.tile(w,4),2-out[act]]
        lower=np.r_[np.maximum(lb-v,-radius*.5),np.maximum(-math.pi-t,-radius),pglo,qglo,np.zeros(4*N+M)]
        upper=np.r_[np.minimum(ub-v,radius*.5),np.minimum(math.pi-t,radius),pghi,qghi,np.full(4*N+M,np.inf)]
        lower[N+ref]=upper[N+ref]=0.
        if left()<=2:return None
        result=linprog(weight,A_ub=lin,b_ub=rhs,A_eq=eq,b_eq=np.r_[-c['p'],-c['q']],bounds=np.c_[lower,upper],method='highs-ipm',
                        options={'time_limit':min(110.,max(.5,left()-1)),'threads':1,'ipm_optimality_tolerance':1.e-7})
        if result.x is None:
            return None
        return result.x[:2*N]
    radius=.004
    for iteration in range(160):
        if left()<2:break
        z=anchor;oldval=best;delta=step(z,radius)
        if delta is None:break
        chosen=0.
        for factor in [1.18,1.,.88,.71,.5,.35,.24,.15,.08,.04,.016,.008,.003,.001]:
            if left()<.25:break
            prior=best;test(z+factor*delta)
            if best<prior:chosen=factor
        if chosen>.79:radius=min(.09,radius*1.4)
        elif chosen<.4:radius*=.63
        if radius<2.e-6 or (oldval-best<.1 and radius<1.e-4):break

"""P0104 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse

def layout(d,a):
    S=d['states'];n=d['nodes'];g=len(a['generator_bus']);E=len(a['f']);states=np.arange(S)
    es,e=np.nonzero(np.arange(E)!=a['offline_branch'][:,None]);gs,ge=np.nonzero(np.arange(g)!=a['offline_generator'][:,None]);node=np.arange(S*n,dtype='i4').reshape(S,n)
    es,e,gs,ge=(z.astype('i4') for z in (es,e,gs,ge));return es,e,gs,ge,node

def linear(d,a):
    S=d['states'];K=S-1;n=d['nodes'];g=len(a['generator_bus']);es,e,gs,ge,node=layout(d,a);f=a['f'][e];t=a['t'][e];gN=a['generator_bus'][ge];Kidx=np.arange(K,dtype='i4');ng=len(ge);ne=len(e);j=np.arange(ng,dtype='i4');outside=gs>0;r=j[outside];u=np.arange(len(r),dtype='i4');z=np.arange(ne,dtype='i4');N=np.arange(n*S,dtype='i4')
    y=a['y'][e];T=a['tap'][e];t2=abs(T)**2;sh=a['bsh'][e]/2;vn=a['vlo'];vx=a['vhi'];Mdelta=float(np.max(a['pcap']/a['alpha']));large_v=vx[f]*vx[t]
    sfmax=np.abs(y+1j*sh)*vx[f]**2/t2+abs(y)*large_v/abs(T);stmax=np.abs(y+1j*sh)*vx[t]**2+abs(y)*large_v/abs(T);max_s=np.maximum(sfmax,stmax)
    weights=np.r_[1.,np.full(K,1/K)];lb=[];ub=[];obj=[];types=[];size=0;J={}
    def var(key,shape,lo,hi,c=0,typ=b'C'):
        nonlocal size
        count=int(np.prod(shape));v=np.arange(size,size+count,dtype='i4').reshape(shape);size+=count;J[key]=v
        lb.append(np.broadcast_to(lo,v.shape).ravel());ub.append(np.broadcast_to(hi,v.shape).ravel());obj.append(np.broadcast_to(c,v.shape).ravel());types.append(np.full(count,typ));return v
    real=var('real',(S,n),-vx,vx);imag=var('imag',(S,n),-vx,vx);v=var('v',(S,n),vn,vx);w=var('w',(S,n),vn**2,vx**2)
    wr=var('wr',ne,-large_v,large_v);wi=var('wi',ne,-large_v,large_v);pf,qf=(var(s,ne,-sfmax,sfmax) for s in ('pf','qf'));pt,qt=(var(s,ne,-stmax,stmax) for s in ('pt','qt'))
    pg=var('pg',ng,0,a['pcap'][ge]);qg=var('qg',ng,a['qlo'][ge],a['qhi'][ge]);delta=var('delta',K,-Mdelta,Mdelta)
    cl,cu,vl,vu=(var(label,len(r),0,1,typ=b'B') for label in ('p_low','p_high','q_low','q_high'))
    pbal=var('pbal',(S,n),-np.inf,np.inf);qbal=var('qbal',(S,n),-np.inf,np.inf);cp=var('cp',(S,n),0,np.inf,weights[:,None]);cq=var('cq',(S,n),0,np.inf,weights[:,None]);
    sigma=var('sigma',ne,0,max_s);cs=var('cs',ne,0,np.inf,weights[es]);cg=var('cg',g,0,np.inf,1)
    mats=[];rhs=[];sense=[]
    def block(count,sign,right,*terms):
        rr=[];cc=[];vv=[]
        for i,col,val in terms:
            a1,b1,c1=np.broadcast_arrays(i,col,val);rr.append(a1.ravel());cc.append(b1.ravel());vv.append(c1.ravel())
        mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(count,size)).tocsr();mat.eliminate_zeros();mats.append(mat);sense.append(np.full(count,sign));rhs.append(np.broadcast_to(right,(count,)))
    def edges(sign,right,*terms):block(ne,sign,right,*[(z,col,val) for col,val in terms])
    def gens(sign,right,*terms):block(len(r),sign,right,*[(u,col,val) for col,val in terms])
    block(S,b'=',0,(np.arange(S),imag[:,0],1));block(S,b'<',0,(np.arange(S),real[:,0],-1))
    for P,Q,sw,A,B,sgn in ((pf,qf,w[es,f],np.conj(y+1j*sh)/t2,np.conj(y)/T,1),
                            (pt,qt,w[es,t],np.conj(y+1j*sh),np.conj(y)/np.conj(T),-1)):
        edges(b'=',0,(P,1),(sw,-A.real),(wr,B.real),(wi,-sgn*B.imag));edges(b'=',0,(Q,1),(sw,-A.imag),(wr,B.imag),(wi,sgn*B.real))
    # A residual equals sigma+ - sigma-. Convex increasing penalties imply
    # the minimum projected epigraph is precisely C(abs(residual)).
    for balance,cost,gen,F,H,load,slope1,slope2,kink in ((pbal,cp,pg,pf,pt,a['demand'],50.,130.,.04),(qbal,cq,qg,qf,qt,a['qload'],34.,90.,.035)):
        block(S*n,b'=',np.tile(load,S),(N,balance.ravel(),-1),(node[gs,gN],gen,1),(node[es,f],F,-1),(node[es,t],H,-1))
        for sign in (-1,1):
            for slope,intercept in ((slope1,0.),(slope2,(slope2-slope1)*kink)):
                block(S*n,b'<',intercept,(N,balance.ravel(),sign*slope),(N,cost.ravel(),-1))
    for slope,intercept in ((45.,0.),(110.,(110-45)*.05)):edges(b'<',intercept,(sigma,slope),(cs,-1))
    G=np.arange(g,dtype='i4');block(g,b'<',0,(G,pg[:g],a['c1']),(G,cg,-1));block(g,b'<',(a['c2']-a['c1'])*a['kink'],(G,pg[:g],a['c2']),(G,cg,-1))
    # Exact projection of p_base + alpha*delta; all dispatches are unchanged
    # outside the finite delta bounds because every unit is then saturated.
    sel=ge[r];first=pg[sel];D=delta[gs[r]-1];pmax=a['pcap'][sel];alpha=a['alpha'][sel];M=pmax+alpha*Mdelta
    gens(b'<',0,(pg[r],1),(first,-1),(D,-alpha),(cl,-M));gens(b'<',0,(pg[r],-1),(first,1),(D,alpha),(cu,-M))
    gens(b'<',pmax,(pg[r],1),(cl,pmax));gens(b'<',0,(pg[r],-1),(cu,pmax))
    # Reactive control uses the base voltage unless the generator reaches its
    # upper (droop down) or lower (droop up) reactive output bound.
    bus=gN[r];base=v[0,bus];post=v[gs[r],bus];dv=vx[bus]-vn[bus];qmin=a['qlo'][sel];qmax=a['qhi'][sel];dq=qmax-qmin
    gens(b'<',0,(post,1),(base,-1),(vl,-dv));gens(b'<',0,(post,-1),(base,1),(vu,-dv))
    gens(b'<',qmax,(qg[r],1),(vl,dq));gens(b'<',-qmin,(qg[r],-1),(vu,dq))
    linear_args=(sparse.vstack(mats,format='csr'),np.concatenate(obj),np.concatenate(sense),np.concatenate(rhs),np.concatenate(types))
    return linear_args,np.concatenate(lb),np.concatenate(ub),J

def verify(d,a,s):
    args,lo,hi,J=linear(d,a);A,c,senses,rhs,types=args;x=np.asarray(s['primal']);bad=dict(passed=False,objective=0.)
    if x.shape!=c.shape or not np.isfinite(x).all():return bad
    def get(key):return x[J[key]]
    residual=A@x-rhs;worst=max(0.,float((lo-x).max()),float((x-hi).max()),float(np.where(senses==b'=',abs(residual),residual).max()),float(abs(x[types==b'B']-np.rint(x[types==b'B'])).max()))
    es,e,gs,ge,idx=layout(d,a);f=a['f'][e];t=a['t'][e];p=get('pg');q=get('qg');v=get('v');V=get('real')+1j*get('imag');T=a['tap'][e];Y=a['y'][e];sh=a['bsh'][e]/2;vf=V[es,f];vt=V[es,t]
    # Independent complex-current replay from physical phasors, including
    # transformer ratios and line charging; flows never use the stored lifts.
    If=(Y+1j*sh)*vf/abs(T)**2-Y*vt/np.conj(T);It=(Y+1j*sh)*vt-Y*vf/T
    Sf=vf*np.conj(If);St=vt*np.conj(It);stored_f=get('pf')+1j*get('qf');stored_t=get('pt')+1j*get('qt');sig=get('sigma')
    bal=np.broadcast_to(-a['demand']-1j*a['qload'],v.shape).copy();np.add.at(bal,(gs,a['generator_bus'][ge]),p+1j*q);np.add.at(bal,(es,f),-Sf);np.add.at(bal,(es,t),-St)
    limf=a['rating'][e]*np.where(a['transformer'][e],1,v[es,f])+sig;limt=a['rating'][e]*np.where(a['transformer'][e],1,v[es,t])+sig
    post=gs>0;g=ge[post];st=gs[post];bus=a['generator_bus'][g];qdiff=v[st,bus]-v[0,bus]
    # Distance to the union of the three reactive-response branches.
    qmiss=np.minimum.reduce([abs(qdiff),np.maximum(abs(q[post]-a['qhi'][g]),np.maximum(qdiff,0)),np.maximum(abs(q[post]-a['qlo'][g]),np.maximum(-qdiff,0))])
    discrepancies=[abs(abs(V)-v),abs(get('w')-abs(V)**2),abs(get('wr')+1j*get('wi')-vf*np.conj(vt)),abs(Sf-stored_f),abs(St-stored_t),abs(Sf)-limf,abs(St)-limt,
                   abs(bal-get('pbal')-1j*get('qbal')),abs(p[post]-np.clip(p[:len(a['pcap'])][g]+a['alpha'][g]*get('delta')[st-1],0,a['pcap'][g])),qmiss]
    worst=max(worst,max(float(z.max()) for z in discrepancies));weights=np.r_[1.,np.full(d['states']-1,1/(d['states']-1))]
    objective=float(get('cg').sum()+weights@(get('cp')+get('cq')).sum(axis=1)+weights[es]@get('cs'))
    def pwl(value,lo,hi,kink):return lo*value+(hi-lo)*np.maximum(value-kink,0)
    p0=p[:len(a['pcap'])];amin=np.maximum.reduce([np.zeros(len(es)),abs(Sf)-limf+sig,abs(St)-limt+sig]);base=pwl(p0,a['c1'],a['c2'],a['kink']).sum()
    physical=base+weights@(pwl(abs(bal.real),50,130,.04)+pwl(abs(bal.imag),34,90,.035)).sum(axis=1)+weights[es]@pwl(amin,45,110,.05)
    return dict(passed=bool(worst<=5e-5),objective=objective,physical_cost=float(physical),max_violation=worst,base_active_losses=float((Sf+St).real[es==0].sum()))

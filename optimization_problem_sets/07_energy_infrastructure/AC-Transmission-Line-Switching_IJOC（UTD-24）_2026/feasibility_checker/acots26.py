"""P0026 registered large-instance feasibility checks."""

from itertools import product
import numpy as np
from scipy import sparse

def constants(a):
    f,t=a['f'],a['t'];lo,hi=a['angle_lo'],a['angle_hi'];u=np.maximum(abs(lo),abs(hi));cm=np.minimum(np.cos(lo),np.cos(hi));half=u/2
    corners=np.array(list(product((0,1),repeat=3)))
    vi=np.where(corners[:,0],a['vhi'][f,None],a['vlo'][f,None]);vj=np.where(corners[:,1],a['vhi'][t,None],a['vlo'][t,None]);prodv=vi*vj
    cosine=np.where(corners[:,2],1,cm[:,None]);sine=np.where(corners[:,2],np.sin(hi)[:,None],np.sin(lo)[:,None]);K=(1-np.cos(u))/u**2
    return vi,vj,prodv,cosine,sine,K,np.cos(half),np.sin(half)-np.cos(half)*half

def linear(d,a):
    n=d['nodes'];e=d['branches'];f,t=a['f'],a['t'];M=d['theta_big_m'];vn=a['vlo'];vx=a['vhi'];lo=a['angle_lo'];hi=a['angle_hi'];y=a['y'];tap=a['tap'];y2=abs(y)**2;t2=abs(tap)**2;rate=a['rating'];bc=a['charge_f'];limit=t2*rate**2/vn[f]**2
    V={};low=[];high=[];cost=[];kinds=[];size=0
    def var(name,dim,lb=-np.inf,ub=np.inf,c=0.,kind=b'C'):
        nonlocal size
        count=int(np.prod(dim));z=np.arange(size,size+count,dtype='i4').reshape(dim);V[name]=z;size+=count
        low.append(np.broadcast_to(lb,z.shape).ravel());high.append(np.broadcast_to(ub,z.shape).ravel());cost.append(np.broadcast_to(c,z.shape).ravel());kinds.append(np.full(count,kind));return z
    pg=var('pg',n,0,a['pcap'],a['c1']);qg=var('qg',n,-a['qcap'],a['qcap']);v=var('v',n,vn,vx);w=var('w',n,vn**2,vx**2);theta=var('theta',n)
    z=var('on',e,0,1,kind=b'B');arc=var('active_angle',e,lo,hi);cos=var('cos',e,-1,1);sin=var('sin',e,-1,1)
    wf=var('wf',e,0,vx[f]**2);wt=var('wt',e,0,vx[t]**2);wr=var('wr',e);wi=var('wi',e)
    pf,qf,pt,qt=(var(key,e,-rate,rate) for key in ('pf','qf','pt','qt'));ell=var('ell',e,0,limit)
    lc=var('lc',(e,8),0,1);ls=var('ls',(e,8),0,1);N=np.arange(n,dtype='i4');E=np.arange(e,dtype='i4');matrices=[];senses=[];rhs=[]
    def block(count,sign,bound,*terms):
        rows=[];cols=[];vs=[]
        for rr,cc,xx in terms:
            rr,cc,xx=np.broadcast_arrays(rr,cc,xx);rows.append(rr.ravel());cols.append(cc.ravel());vs.append(xx.ravel())
        mat=sparse.coo_matrix((np.concatenate(vs),(np.concatenate(rows),np.concatenate(cols))),shape=(count,size)).tocsr();mat.eliminate_zeros()
        matrices.append(mat);senses.append(np.full(count,sign));rhs.append(np.broadcast_to(bound,(count,)))
    def branch(sign,bound,*terms):
        block(e,sign,bound,*[(E if col.ndim==1 else E[:,None],col,coef) for col,coef in terms])

    block(n,b'=',a['demand'],(N,pg,1),(f,pf,-1),(t,pt,-1))
    block(n,b'=',a['qload'],(N,qg,1),(N,w,-a['shunt_q']),(f,qf,-1),(t,qt,-1))
    block(1,b'=',0,(0,theta[0],1));block(n,b'<',-vn*vx,(N,w,1),(N,v,-(vn+vx)))
    for s in (-1,1):branch(b'<',M,(arc,s),(theta[f],-s),(theta[t],s),(z,M))
    branch(b'<',0,(arc,1),(z,-hi));branch(b'<',0,(arc,-1),(z,lo))
    # Complex flows use S_f=conj(Y+j b_f)*w_f/|T|²-conj(Y)*W/T
    # and S_t=conj(Y+j b_t)*w_t-conj(Y)*conj(W)/conj(T).
    for P,Q,sw,A,B,imag_sign in ((pf,qf,wf,np.conj(y+1j*bc)/t2,np.conj(y)/tap,1),
                                  (pt,qt,wt,np.conj(y+1j*a['charge_t']),np.conj(y)/np.conj(tap),-1)):
        branch(b'=',0,(P,1),(sw,-A.real),(wr,B.real),(wi,-imag_sign*B.imag))
        branch(b'=',0,(Q,1),(sw,-A.imag),(wr,B.imag),(wi,imag_sign*B.real))
    for bus,sw in ((f,wf),(t,wt)):
        branch(b'<',vx[bus]**2,(w[bus],1),(sw,-1),(z,vx[bus]**2));branch(b'<',-vn[bus]**2,(w[bus],-1),(sw,1),(z,-vn[bus]**2))
        branch(b'<',0,(sw,-1),(z,vn[bus]**2));branch(b'<',0,(sw,1),(z,-vx[bus]**2))
    vi,vj,pair,ce,se,K,hcos,hint=constants(a);sec=(np.cos(hi)-np.cos(lo))/(hi-lo)
    branch(b'<',0,(cos,-1),(arc,sec),(z,np.cos(lo)-sec*lo))
    for s in (-1,1):branch(b'<',0,(sin,s),(arc,-s*hcos),(z,-hint))
    # Corner hulls also impose the original bounds on sin and cos.
    for lam,trig,coord,prod in ((lc,ce,cos,wr),(ls,se,sin,wi)):
        branch(b'=',0,(lam,1),(z,-1));branch(b'=',0,(lam,trig),(coord,-1));branch(b'=',0,(lam,pair*trig),(prod,-1))
        for bus,vertex in ((f,vi),(t,vj)):
            branch(b'<',-vn[bus],(lam,vertex),(v[bus],-1),(z,-vn[bus]));branch(b'<',vx[bus],(lam,-vertex),(v[bus],1),(z,vx[bus]))
    branch(b'=',0,(lc,pair),(ls,-pair));branch(b'<',0,(wr,np.tan(lo)),(wi,-1));branch(b'<',0,(wr,-np.tan(hi)),(wi,1))
    delta=np.cos((hi-lo)/2);phase=(hi+lo)/2;vs=vn+vx
    for va,vb in ((vx,vn),(vn,vx)):
        bound=va[f]*va[t]*delta*(vb[f]*vb[t]-va[f]*va[t]);sprod=vs[f]*vs[t]
        branch(b'<',0,(wr,-sprod*np.cos(phase)),(wi,-sprod*np.sin(phase)),(wf,va[t]*delta*vs[f]),(wt,va[f]*delta*vs[t]),(z,bound))
    branch(b'=',0,(ell,1),(wf,(-y2+bc**2)/t2),(wt,-y2),(wr,2*y2*tap.real/t2),(wi,2*y2*tap.imag/t2),(qf,2*bc))
    branch(b'<',0,(ell,1),(z,-limit))
    A=sparse.vstack(matrices,format='csr');args=(A,np.concatenate(cost),np.concatenate(senses),np.concatenate(rhs),np.concatenate(kinds))
    return args,np.concatenate(low),np.concatenate(high),V

def verify(d,a,s):
    args,lb,ub,J=linear(d,a);A,c,sense,rhs,_=args;x=np.asarray(s['primal']);bad=dict(passed=False,objective=0.)
    if x.shape!=c.shape or not np.isfinite(x).all():return bad
    residual=A@x-rhs;worst=max(0.,float((lb-x).max()),float((x-ub).max()),float(np.where(sense==b'=',abs(residual),residual).max()))
    z=x[J['on']];v=x[J['v']];w=x[J['w']];l=x[J['ell']];f=a['f'];t=a['t'];rate=a['rating'];t2=abs(a['tap'])**2
    sf=x[J['pf']]+1j*x[J['qf']];st=x[J['pt']]+1j*x[J['qt']];wr=x[J['wr']]+1j*x[J['wi']];y=a['y'];T=a['tap']
    orig_f=np.conj(y+1j*a['charge_f'])*x[J['wf']]/t2-np.conj(y)*wr/T
    orig_t=np.conj(y+1j*a['charge_t'])*x[J['wt']]-np.conj(y)*np.conj(wr)/np.conj(T)
    pg=x[J['pg']];qg=x[J['qg']];supply=pg+1j*qg-a['demand']-1j*(a['qload']+a['shunt_q']*w)
    np.add.at(supply,f,-sf);np.add.at(supply,t,-st)
    res=(abs(z-np.round(z)),v*v-w,x[J['cos']]+constants(a)[5]*x[J['active_angle']]**2-z,
         abs(sf)**2-w[f]*l/t2,abs(sf)**2-rate**2*z,abs(st)**2-rate**2*z,abs(sf-orig_f),abs(st-orig_t),abs(supply))
    worst=max(worst,max(float(i.max()) for i in res));cost=a['c1']@pg+a['c2']@(pg**2)
    return dict(passed=bool(worst<=2e-5),objective=float(cost),max_violation=worst,active_losses=float((sf+st).real.sum()),energized_lines=int(np.rint(z).sum()),solution_scope='ACOTS-QC')

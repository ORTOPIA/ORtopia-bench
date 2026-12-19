"""P0485 registered large-instance feasibility checks."""

from array import array
from fractions import Fraction as F
from zipfile import ZipFile
import ast, math, struct, sys

Q=1<<22

C=1024

KEYS=('intercept','linear','curvature','service','lead','variability','ring','cross','next','expedite_ratio')

def check(test):
    if not test:raise ValueError('Market or workload certificate failed')

def vector(z,key,n):
    with z.open(key+'.npy') as f:
        check(f.read(8)==b'\x93NUMPY\x01\x00');k,=struct.unpack('<H',f.read(2));check(k<1024)
        check(ast.literal_eval(f.read(k).decode('ascii'))==dict(descr='<i4',fortran_order=False,shape=(n,)))
        v=array('i');v.frombytes(f.read(4*n));check(not f.read(1) and v.itemsize==4 and len(v)==n)
    if sys.byteorder!='little':v.byteswap()
    return v

def point(x):return (F(x),F(x))

def add(a,b):return a[0]+b[0],a[1]+b[1]

def neg(a):return -a[1],-a[0]

def minus(a,b):return add(a,neg(b))

def mul(a,b):
    v=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]);return min(v),max(v)

def div(a,b):
    check(b[0]>0);return mul(a,(1/b[1],1/b[0]))

def sqrt(a):
    check(a[0]>0);s=1<<49
    def floor(q):return math.isqrt(q.numerator*s*s//q.denominator)
    return F(floor(a[0]),s),F(floor(a[1])+1,s)

def enclosure(total,weight,err):return F(total,Q)-weight*err,F(total,Q)+weight*err

def dense_enclosures(folder, vectors):
    # Compute the low-rank contribution in blocks with at most 1024 terms
    # per reduction. Coefficients are in [0,1], vectors in [0,4*Q].
    # At most 1024+1024+16 rounded operations along every contribution
    # give an absolute error < 0.01 tick (40*6*4*Q*2100*2**-52).
    # Round to the nearest tick and reserve a full tick in each residual.
    import numpy as np
    with np.load(folder/'data.npz',allow_pickle=False) as archive:
        if 'demand_factor' not in archive:return None
        matrix=archive['demand_factor']
    n=len(vectors[0])
    check(matrix.shape==(n,6) and n<=1024**2 and matrix.dtype==np.float64)
    check(np.all((matrix>=0)&(matrix<=1)))
    diag=np.sum(matrix*matrix,axis=1)
    out=[]
    for raw in vectors:
        v=np.asarray(raw,dtype=np.float64)
        pieces=[np.sum(matrix[j:j+1024]*v[j:j+1024,None],axis=0) for j in range(0,n,1024)]
        sums=np.sum(pieces,axis=0)
        y=(40./n)*(np.sum(matrix*sums,axis=1)-diag*v)
        out.append(np.rint(y).astype(np.int64))
    return out

def coefficients(folder,d):
    n=d['products'];D=d['service_denominator'];check(d['price_scale']==C)
    with ZipFile(folder/'data.npz') as z:a,b,c,s,lead,xi,ring,cross,to,cost=(vector(z,k,n) for k in KEYS)
    with ZipFile(folder/'workload-market-proof.npz') as z:
        qh,qb,ql,qr,zz=(vector(z,k,n) for k in ('hat','bar','left','right','direction'));mult=vector(z,'capacity_dual',3)
    ul,uc,ur=mult;check(ul<uc<ur)
    back=array('i',[-1])*n
    for i,j in enumerate(to):check(0<=j<n and back[j]==-1 and i!=j);back[j]=i
    resid=[0]*5;minq=min(min(q) for q in (qh,qb,ql,qr));maxq=max(max(q) for q in (qh,qb,ql,qr))
    check(minq>0 and maxq<4*Q and all(0<k<4*Q for k in zz))
    m=10**9;maxw=0;pmin=10000*Q*Q;pmax=0;pminbar=pmin;sumlead=sumvar=sumzl=sumhr=sumq=sumsl=sumsr=sumslvar=sumslead=sumsh=ws=0
    xvals=(qh,qb,ql,qr);duals=(0,uc,ul,ur)
    dense=dense_enclosures(folder,xvals+(zz,))
    reserve=1 if dense is not None else 0
    for i in range(n):
        j=(i+1)%n;k=i-1;f=to[i];h=back[i];w0,w1,w2,w3=ring[i],ring[k],cross[i],cross[h];row=w0+w1+w2+w3+240*reserve
        check(min(w0,w1,w2,w3,b[i],c[i],a[i],s[i],lead[i],xi[i],cost[i])>0 and (i==0 or cost[i]<=cost[k]))
        m=min(m,b[i]-row);maxw=max(maxw,row)
        for z,(vec,u) in enumerate(zip(xvals,duals)):
            x=vec[i];off=w0*vec[j]+w1*vec[k]+w2*vec[f]+w3*vec[h]
            if dense is not None:off+=int(dense[z][i])
            err=2*reserve*Q+abs((a[i]*Q-2*b[i]*x-2*off-u*s[i])*Q-3*c[i]*x*x);resid[z]=max(resid[z],err)
            if z in (0,1):
                price=(a[i]*Q-b[i]*x-off)*Q-c[i]*x*x;pmin=min(pmin,price-reserve*Q)
                if z==1:pmax=max(pmax,price-reserve*Q);pminbar=min(pminbar,price+reserve*Q)
        v=zz[i];off=w0*zz[j]+w1*zz[k]+w2*zz[f]+w3*zz[h]
        if dense is not None:off+=int(dense[4][i])
        resid[4]=max(resid[4],reserve*Q+abs((s[i]*Q-b[i]*v-off)*Q-3*c[i]*qh[i]*v))
        si=s[i];ws+=si;sumq+=qh[i];sumsh+=si*qh[i];sumsl+=si*ql[i];sumsr+=si*qr[i];sumzl+=si*v
        s2=(d['variability_scale']+xi[i])*si*si;s1=si*lead[i]
        sumslvar+=s2;sumvar+=s2*qb[i];sumslead+=s1;sumlead+=s1*qb[i]
    check(m>0);maxs=max(s);maxc=max(c)
    # Poincare–Miranda on a small box: diagonal dominance controls the sign of each
    # gradient component on opposite faces. Strict concavity makes the root unique.
    eps=[F(r,2*m*Q*Q)+F(1,Q*Q) for r in resid[:4]]
    ehat,ec,el,er=eps
    ebar=ec+F(maxs*max(uc-ul,ur-uc),2*m*Q)
    check(F(sumsl,Q)-el*ws>D>F(sumsr,Q)+er*ws)
    check(F(minq,Q)>max(ehat,ebar,el,er))
    maxx=F(maxq,Q);pe=(max(b)+maxw+maxc*(2*maxx+max(ehat,ebar)))*max(ehat,ebar)
    check(F(pmin,Q*Q)>pe and F(pminbar,Q*Q)+pe<F(pmax,Q*Q)-pe)
    # Recover B(qhat)^(-1) service. Its diagonal depends on the true uncapped nominal rates.
    ez=(F(resid[4],Q*Q)+3*maxc*ehat*F(max(zz),Q))/m
    L=enclosure(sumq,n,ehat);M=enclosure(sumsh,ws,ehat);sz=enclosure(sumzl,ws,ez)
    root=sqrt(L);alpha=div(point(D*D),mul(point(C),mul(L,sz)));kappa=mul(root,minus(div(M,point(D)),point(1)))
    var=div(mul(L,enclosure(sumvar,sumslvar,ebar)),point(d['variability_scale']*D*D))
    width=div(mul(root,enclosure(sumlead,sumslead,ebar)),point(d['lead_scale']*D))
    boundary=div(point(cost[-1]),root);check(min(alpha[0],var[0],width[0],boundary[0])>0)
    return dict(alpha=alpha,kappa=kappa,variance=var,width=width,boundary=boundary),dict(products_replayed=n,positive_nominal_flows_all=True,
        market_size=list(map(str,L)),capacity_shadow_bracket=[str(F(ul,Q)),str(F(ur,Q))],minimum_diagonal_dominance=m,
        nominal_coordinate_error=str(ehat),capacity_coordinate_error=str(ebar),inverse_Hessian_direction_error=str(ez),
        minimum_price_lower=str((F(pmin,Q*Q)-pe)/C),full_capacity_price_minimum_upper=str((F(pminbar,Q*Q)+pe)/C),positive_full_capacity_price_maximum_lower=str((F(pmax,Q*Q)-pe)/C),
        restored_nonlinear_cubic_revenue=True,heterogeneous_two_cycle_interactions=True)

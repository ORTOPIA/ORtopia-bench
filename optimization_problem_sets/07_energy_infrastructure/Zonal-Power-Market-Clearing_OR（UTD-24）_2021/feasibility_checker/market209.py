"""P0209 registered large-instance feasibility checks."""

from fractions import Fraction as Q
import numpy as np
from scipy.spatial import ConvexHull

def physical_rows(a,out):
    # Independent coordinates are (p0,p1,p2,j), with injection j at node 0.
    # The shared zone's second bus has injection p0-j and the slack bus p3.
    map_=np.array([[0,0,0,1],[1,0,0,-1],[0,1,0,0],[0,0,1,0],[-1,-1,-1,0]],dtype=int)
    edge=[i for i in range(len(a["tail"])) if i!=out]
    incidence=np.zeros((len(edge),5),dtype=int)
    for i,e in enumerate(edge):
        incidence[i,int(a["tail"][e])]=1;incidence[i,int(a["head"][e])]=-1
    E=incidence[:,:4];BE=E*a["susceptance"][edge,None]
    aug=[[Q(int(x)) for x in row] for row in np.c_[E.T@BE,map_[:4]]]
    for k in range(4):
        j=next(j for j in range(k,4) if aug[j][k])
        aug[k],aug[j]=aug[j],aug[k]
        div=aug[k][k];aug[k]=[val/div for val in aug[k]]
        for j in range(4):
            if j!=k:
                factor=aug[j][k];aug[j]=[v-factor*w for v,w in zip(aug[j],aug[k])]
    H=BE@np.array([line[4:] for line in aug],dtype=object)
    qs=np.bincount(a["cn"],weights=a["load_qty"],minlength=5).astype(int)
    cap=np.bincount(a["gn"],weights=a["rtcap"],minlength=5).astype(int)
    outrows=[]
    for mat,plus,minus in ((H,a["thermal"][edge],a["thermal"][edge]),(map_,cap-qs,qs)):
        for i in range(len(mat)):
            line=tuple(Q(v) if isinstance(v,Q) else Q(int(v)) for v in mat[i])
            outrows.extend([(line,int(plus[i])),(tuple(-v for v in line),int(minus[i]))])
    return outrows

def facets(a):
    half=set()
    for out in range(-1,len(a["tail"])):
        rows=physical_rows(a,out);lows=[];highs=[]
        for r,b in rows:
            if r[-1]==0:
                half.add(tuple(v/b for v in r[:-1]))
            elif r[-1]>0:highs.append((r,b))
            else:lows.append((r,b))
        # Fourier-Motzkin eliminates the internal injection separately after each outage.
        for l,b in lows:
            for h,c in highs:
                val=h[-1]*b-l[-1]*c
                half.add(tuple((h[-1]*v-l[-1]*w)/val for v,w in zip(l[:-1],h[:-1])))
    half.discard((Q(),Q(),Q()))
    normals=sorted(half);vf=np.array(normals,dtype=float);hull=ConvexHull(vf)
    # Qhull proposes the polar boundary triangles. Verify their orientations
    # against every eliminated halfspace using the original rational coefficients.
    for face in hull.simplices:
        a0,b0,c0=(np.asarray(normals[i],dtype=object) for i in face)
        e=b0-a0;f=c0-a0
        exterior=(e[1]*f[2]-e[2]*f[1],e[2]*f[0]-e[0]*f[2],e[0]*f[1]-e[1]*f[0])
        offset=sum(s*t for s,t in zip(exterior,a0))
        if not offset:raise ValueError("Degenerate projection boundary")
        if any((sum(s*t for s,t in zip(exterior,x))-offset)*offset>0 for x in normals):
            raise ValueError("Non-supporting projection boundary")
    # Every normalized inequality is a point of the polar. Its vertices are
    # exactly the irredundant projected facets because zero is strictly interior.
    take=sorted(hull.vertices);v=vf[take]
    scales=np.max(np.abs(v),axis=1)
    return np.c_[v/scales[:,None],np.zeros(len(v))],1./scales

def verify(d,a,sol):
    G,H,K,C=(d[k] for k in ("generators","slow","orders_per_generator","consumers"));Z,R=4,2
    V,W=facets(a);order=["u","v","w","x","y","p","sg","si","tau","nu","sc","sr","rho","price","phi","gamma"]
    sizes=[H,G*K,G,C,R,Z,H,G*K,G,G,C,R,Z,R,1,len(W)]
    vals=[np.asarray(sol[k],dtype=float) for k in order]
    if any(v.shape!=(n,) or not np.isfinite(v).all() for v,n in zip(vals,sizes)):return dict(passed=False,objective=0.)
    u,v,w,x,y,net,sg,si,tau,nu,sc,sr,rho,pr,phi,gamma=vals
    v=v.reshape(G,K);si=si.reshape(G,K)
    gz=a["market"][a["gn"]];cz=a["market"][a["cn"]];r=gz//2
    q=a["bid_qty"];qr=a["qr"];ql=a["ql"];qc=a["load_qty"];rr=a["need"]
    def worst(values):return max(0.,*(float(np.max(arr,initial=0)) for arr in values))
    err=worst([-arr for arr in (u,v,w,x,y,sg,si,tau,nu,sc,sr,pr,gamma)]+[arr-1 for arr in (u,v,w,x,y)]+[abs(u-np.rint(u))])
    supply=(q*v).sum(axis=1);reserve=qr*w
    err=max(err,worst([v[:H]-u[:,None],w[:H]-u,supply+reserve+np.r_[ql*u,np.zeros(G-H)]-a["qg"],
        ql*rho[gz[:H]]+si[:H].sum(axis=1)+tau[:H]-ql*nu[:H]-a["start"]-a["M"]*(1-u)-sg,
        q*(rho[gz,None]-nu[:,None]-a["bid_price"])-si,qr*(pr[r]-nu)-tau,qc*(rho[cz]-a["load_price"])-sc,
        rr*(1-y)-np.bincount(r,weights=reserve,minlength=R),rr*(pr-a["reserve_price"])-sr,
        abs(net-(np.bincount(gz,weights=supply+np.r_[ql*u,np.zeros(G-H)],minlength=Z)-np.bincount(cz,weights=qc*(1-x),minlength=Z))),
        abs(rho+phi+V.T@gamma),abs(net.sum()),V@net-W]))
    cost=float(a["start"]@u+np.sum(a["bid_price"]*q*v)+(qc*a["load_price"])@x+(rr*a["reserve_price"])@y)
    support=rho@np.bincount(cz,weights=qc,minlength=Z)+rr@pr-sg.sum()+si[H:].sum()+tau[H:].sum()-a["qg"]@nu-sc.sum()-sr.sum()-W@gamma
    err=max(err,float(cost-support))
    # Replay original physical DC inequalities before projecting away the intrazonal flow.
    # Each pair of signs bounds the admissible split of zone 0's injection.
    physical=0.
    for out in range(-1,len(a["tail"])):
        lo=-np.inf;hi=np.inf
        for coeff,limit in physical_rows(a,out):
            qsplit=float(coeff[-1]);remaining=float(limit)-np.asarray(coeff[:3],dtype=float)@net[:3]
            if qsplit>0:hi=min(hi,remaining/qsplit)
            elif qsplit<0:lo=max(lo,remaining/qsplit)
            else:physical=max(physical,-remaining)
        physical=max(physical,lo-hi)
    return dict(passed=bool(max(err,physical)<=2e-5+abs(cost)*5e-14),objective=cost,max_source_violation=err,
                max_unprojected_DC_violation=physical,source_nminus1_networks=1+len(a["tail"]),slow_committed=int(np.rint(u).sum()))

"""P0174 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse

def arcs(stops):
    source,destination=np.nonzero(np.ones((stops+1,stops+1),dtype=bool))
    destination=destination+1
    keep=source!=destination
    return source[keep].astype(np.int32),destination[keep].astype(np.int32)

def assemble(d,a):
    S,R,P,I,U=(d[k] for k in ("racks","robots","pickers","orders","skus"))
    rack,sku=np.nonzero(a["stock"]);K=len(rack);qty=a["stock"][rack,sku]
    h=d["handling"];M=(R+P)*(S+1)*int(max(a["travel"].max(),a["first"].max()))+R*S*U*h+h*U+int(a["travel"].max())+1
    size=0;vars={};ub=[];kind=[]
    def col(k,shape,t=b"C",upper=np.inf):
        nonlocal size
        c=int(np.prod(shape));ix=np.arange(size,size+c,dtype=np.int32).reshape(shape);size+=c;vars[k]=ix
        ub.append(np.broadcast_to(upper,shape).ravel());kind.append(np.full(c,t));return ix
    alpha=col("orders",(R,I),b"B",1);visit=col("robots_at",(R,S),b"B",1);pick=col("pickers_at",(P,S),b"B",1)
    x=col("quantity",(R,K),upper=qty);mu=col("uses",(R,K),b"B",1)
    arrival=col("robot_arrival",(R,S+2));theta=col("picker_arrival",(P,S+2));rho=col("start",(R,S))
    dur=col("duration",(R,S));finish=col("last_service",(S,));makespan=col("makespan",(1,))
    rr=[];cc=[];vv=[];rhs=[];op=[];count=0
    def row(shape,s,bound=0):
        nonlocal count
        n=int(np.prod(shape));ids=np.arange(count,count+n,dtype=np.int32).reshape(shape);count+=n
        op.append(np.full(n,s));rhs.append(np.broadcast_to(bound,shape).ravel());return ids
    def put(rows,cols,coef=1):
        r,c,v=np.broadcast_arrays(rows,cols,coef)
        rr.append(r.ravel());cc.append(c.ravel());vv.append(v.ravel())
    w=row(I,b"=",1);put(w,alpha)
    w=row(R,b"<",d["order_capacity"]);put(w[:,None],alpha)
    for k in ("weight","volume"):
        w=row(R,b"<",d[k+"_capacity"]);put(w[:,None],x,a[k][sku])
    w=row((R,U),b"=");put(w[:,sku],x)
    ii,uu=np.nonzero(a["demand"]);put(w[:,uu],alpha[:,ii],-a["demand"][ii,uu])
    w=row(S,b"<",1);put(w,pick)
    w=row(S,b"<");put(w,pick);put(w,visit,-1)
    w=row(K,b"<",qty);put(w,x)
    w=row((R,S),b"<");put(w,visit);put(w[:,None,:],pick[None,:,:],-1)
    w=row((R,S),b"<");put(w,visit);put(w[:,rack],mu,-1)
    for var in (arrival[:,1:-1],rho):
        w=row((R,S),b"<");put(w,var);put(w,visit,-M)
    w=row((P,S),b"<");put(w,theta[:,1:-1]);put(w,pick,-M)
    w=row((R,K),b"<");put(w,mu);put(w,x,-1)
    w=row((R,K),b"<");put(w,x);put(w,mu,-qty)
    w=row((R,K),b"<");put(w,x);put(w,visit[:,rack],-qty)
    for var in (arrival[:,None,1:-1],theta[None,:,1:-1]):
        w=row((R,P,S),b"<",2*M);put(w,var);put(w,rho[:,None,:],-1);put(w,visit[:,None,:],M);put(w,pick[None,:,:],M)
    w=row((R,S),b"=");put(w,dur);put(w[:,rack],mu,-h)
    w=row((R,S),b"<");put(w,rho);put(w,dur);put(w,finish,-1)
    def path(key,sites):
        n,N=sites.shape;i,j=arcs(N);A=len(i)
        edge=col(key+"_arc",(n,A),b"B",1);rank=col(key+"_rank",(n,N+2),b"I",N+1)
        visit_count=col(key+"_count",(n,),upper=N)
        w=row(n,b"=");put(w,visit_count);put(w[:,None],sites,-1)
        w=row(n,b"=");put(w,rank[:,0])
        for vertices,endpoint in ((i,0),(j,N+1)):
            hit=vertices==endpoint
            w=row(n,b"=",1);put(w[:,None],edge[:,hit])
            interior=~hit
            w=row((n,N),b"=");put(w[:,vertices[interior]-1],edge[:,interior]);put(w,sites,-1)
        w=row((n,N),b"<");put(w,rank[:,1:-1]);put(w,visit_count[:,None],-1)
        w=row((n,A),b"<",N+1);put(w,rank[:,i]);put(w,rank[:,j],-1);put(w,edge,N+2)
        return i,j,edge
    i,j,robot=path("robot",visit);_,_,picker=path("picker",pick);si,sj,seq=path("sequence",visit.T)
    w=row(R,b"<");put(w,arrival[:,-1]);put(w,makespan,-1)
    origin=i==0;inter=~origin
    for idx,(family,tms,first,tr) in enumerate(((robot,arrival,a["first"][:R],a["travel"][0]),
                                                (picker,theta,a["first"][R:],a["travel"][1]))):
        n=family.shape[0]
        w=row((n,int(origin.sum())),b"<");put(w,family[:,origin],first[:,j[origin]-1]);put(w,tms[:,j[origin]],-1)
        left=i[inter]-1;right=j[inter];travel=tr[left,right-1]
        w=row((n,len(left)),b"<",M-travel.astype(float));put(w,family[:,inter],M);put(w,tms[:,right],-1)
        if idx==0:put(w,rho[:,left]);put(w,dur[:,left])
        else:put(w,finish[left])
    between=(si>0)&(sj<R+1);left=si[between]-1;right=sj[between]-1
    w=row((S,len(left)),b"<",M);put(w,seq[:,between],M);put(w,rho[left].T);put(w,dur[left].T);put(w,rho[right].T,-1)
    m=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(count,size))
    obj=np.zeros(size);obj[makespan]=1
    return m,obj,np.concatenate(op),np.concatenate(rhs),np.concatenate(kind),np.concatenate(ub),vars

def verify(d,a,sol):
    mat,obj,op,rhs,kind,ub,ids=assemble(d,a);ix=np.asarray(sol["index"]);vals=np.asarray(sol["value"])
    if ix.dtype.kind not in "iu" or ix.shape!=vals.shape or not np.isfinite(vals).all() or np.any(ix<0) or np.any(ix>=len(ub)) or len(np.unique(ix))!=len(ix):
        return dict(passed=False,objective=0)
    x=np.zeros(len(ub));x[ix]=vals
    res=mat.tocsr()@x-rhs;err=max(np.max(res,initial=0),np.max(-res[op==b"="],initial=0),np.max(-x,initial=0),
                                  np.max(x-ub,initial=0),np.max(abs(x[kind!=b"C"]-np.rint(x[kind!=b"C"])),initial=0))
    qty=x[ids["quantity"]];order=x[ids["orders"]];rack,sku=np.nonzero(a["stock"])
    by_sku=np.zeros((d["robots"],d["skus"]))
    for r in range(d["robots"]):np.add.at(by_sku[r],sku,qty[r])
    physical=max(np.max(abs(order@a["demand"]-by_sku)),np.max(qty.sum(axis=0)-a["stock"][rack,sku],initial=0),
                 np.max(by_sku@a["weight"]-d["weight_capacity"],initial=0),np.max(by_sku@a["volume"]-d["volume_capacity"],initial=0))
    return dict(passed=bool(max(err,physical)<1e-4),objective=float(x[ids["makespan"]][0]),
                max_row_violation=float(err),stock_assignment_error=float(physical),racks_used=int((x[ids["pickers_at"]].sum(axis=0)>.5).sum()))

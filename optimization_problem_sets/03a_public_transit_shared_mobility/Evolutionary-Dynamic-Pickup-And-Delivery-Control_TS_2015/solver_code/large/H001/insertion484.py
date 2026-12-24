"""Three-stage nonanticipative pickup/delivery insertion with vehicles still en route."""
from itertools import combinations
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    return dict(full_three_epochs=d["decision_epochs"]==3,both_spatial_dimensions=bool(np.all(np.ptp(a["last"].reshape(-1,2),axis=0)>5)),
            competing_vehicle_capacity=bool(np.all(a["capacity"]>=1) and a["capacity"].max()>1),
            distinct_conditional_future=bool(np.array_equal(a["last"][0],a["last"][1]) is False),
            positive_branch_law=bool(a["wmid"].min()>0 and a["wlast"].min()>0),
            route_may_span_next_call=bool(np.max(np.sum(abs(a["first"][::2]-a["first"][1::2]),axis=1))>a["first_interval"].min()))


def point(x):return tuple(map(int,x))


def initial(a):
    # Each initial route has one already-promised passenger, still awaiting pickup.
    return tuple((point(anchor),0,((point(a["first"][2*i]),1),(point(a["first"][2*i+1]),-1))) for i,anchor in enumerate(a["anchors"]))


def distance(x,y):return abs(x[0]-y[0])+abs(x[1]-y[1])


def advance(car,minutes):
    xy,load,route=car
    for i,(dest,change) in enumerate(route):
        dt=distance(xy,dest)
        if dt>minutes:
            dx=dest[0]-xy[0];xstep=min(abs(dx),minutes);dy=dest[1]-xy[1]
            return ((xy[0]+int(np.sign(dx))*xstep,xy[1]+int(np.sign(dy))*(minutes-xstep)),load,route[i:])
        minutes-=dt;xy=dest;load+=change
    return xy,load,()


def placements(car,cap):
    _,load,route=car
    # Negative indices identify the new pickup and delivery, existing indices
    # retain their original order and identity, including onboard passengers.
    for p,q in combinations(range(len(route)+2),2):
        seq=list(range(len(route)));seq.insert(p,-1);seq.insert(q,-2)
        z=load
        for i in seq:
            z+=1 if i==-1 else -1 if i==-2 else route[i][1]
            if not 0<=z<=cap:break
        else:yield seq


def actions(state,request,capacity):
    new=((point(request[0]),1),(point(request[1]),-1))
    for j,car in enumerate(state):
        for sequence in placements(car,capacity[j]):
            route=tuple(new[-i-1] if i<0 else car[2][i] for i in sequence)
            yield state[:j]+((car[0],car[1],route),)+state[j+1:]


def cost(car):
    xy,load,route=car;elapsed=value=0
    for dest,change in route:
        travel=distance(xy,dest);elapsed+=travel;value+=load*travel+(elapsed if change>0 else 0)
        load+=change;xy=dest
    return value


def terminal_costs(state,requests,capacity):
    K=len(requests);out=np.empty((K,2),np.int32)
    for j,car in enumerate(state):
        xy,initial_load,route=car
        places=[np.asarray(x) for x,_ in route]+[requests[:,1],requests[:,0]]
        # Pairwise travel applies to every insertion of this terminal request.
        pts=places+[np.asarray(xy)];size=len(places);dist={}
        for u in range(size+1):
            for v in range(u):
                dist[u,v]=dist[v,u]=np.abs(pts[u]-pts[v]).sum(axis=-1,dtype=np.int32)
        best=np.full(K,np.iinfo(np.int32).max,np.int32)
        for sequence in placements(car,capacity[j]):
            prev=size;load=initial_load;elapsed=0;value=0
            for i in sequence:
                idx=i if i>=0 else size+i;travel=dist[prev,idx];elapsed=elapsed+travel
                change=route[i][1] if i>=0 else 1 if i==-1 else -1
                value=value+load*travel+(elapsed if change>0 else 0);load+=change;prev=idx
            best=np.minimum(best,value)
        out[:,j]=best+cost(state[1-j])
    return out


def branches(d,a):
    root=initial(a);baseline=sum(map(cost,root));first=list(actions(root,a["root"],a["capacity"]))
    middle=[];parent=[]
    for i,choice in enumerate(first):
        for j,request in enumerate(a["mid"]):
            current=tuple(advance(car,int(a["first_interval"][j])) for car in choice)
            successors=list(actions(current,request,a["capacity"]))
            parent.append((i,j,len(successors)))
            middle.extend((j,tuple(advance(car,int(a["second_interval"][j])) for car in v)) for v in successors)
    return baseline,len(first),parent,middle


def table(d,a):
    if not isinstance(a,dict):a={n:a[n] for n in a.files}
    base,R,parents,middle=branches(d,a);K=d["terminal_branches"]
    leaf=np.empty((len(middle),K,2),dtype=np.int32)
    for i,(j,st) in enumerate(middle):leaf[i]=terminal_costs(st,a["last"][j],a["capacity"])
    return base,R,parents,leaf


def assemble(d,a):
    base,R,parents,prices=table(d,a);J,K=d["early_branches"],d["terminal_branches"];B=len(parents);N=len(prices)
    nleaf=N*K;nr=1+B+nleaf;nv=R+N+2*nleaf
    # These variables are nonanticipative action probabilities conditional on
    # the exogenous observations. A deterministic optimum exists in this LP.
    pcount=np.array([n for i,j,n in parents],dtype=np.int32);ps=np.repeat(np.arange(B,dtype=np.int32),pcount)
    sub=np.arange(nleaf,dtype=np.int32);r=np.r_[np.zeros(R,np.int32),np.arange(B,dtype=np.int32)+1,ps+1,1+B+sub,np.repeat(1+B+sub,2)]
    col=np.r_[np.arange(R,dtype=np.int32),np.repeat(np.arange(R,dtype=np.int32),J),R+np.arange(N,dtype=np.int32),R+sub//K,R+N+np.arange(2*nleaf,dtype=np.int32)]
    data=np.r_[np.ones(R),-np.ones(B),np.ones(N),-np.ones(nleaf),np.ones(2*nleaf)]
    mat=sparse.coo_matrix((data,(r,col)),shape=(nr,nv))
    j=ps%J;weights=a["wmid"][j,None].astype(np.int32)*a["wlast"][j].astype(np.int32)
    denom=int(a["wmid"].sum())*int(a["wlast"][0].sum())
    costs=np.r_[np.zeros(R+N),((prices-base)*weights[:,:,None]/denom).ravel()]
    args=(mat,costs,np.full(nr,b"="),np.r_[1.,np.zeros(nr-1)],np.full(nv,b"C"),np.ones(nv))
    return args,(R,N,ps,K)


def build(env,d,a):
    args,(R,N,ps,K)=assemble(d,a);model=csc_model(env,*args)
    def reader(v):
        return dict(root=v[:R],middle=v[R:R+N],last=np.asarray(v[R+N:]).reshape(N,K,2))
    return model,None,reader


def verify(d,a,sol):
    # Independently reconstruct every physical terminal cost. A single flow
    # up to each observed history enforces causal decisions in the whole tree.
    if not isinstance(a,dict):a={n:a[n] for n in a.files}
    base,R,parents,leaf=table(d,a);J,K=d["early_branches"],d["terminal_branches"]
    r,m,y=(np.asarray(sol[z]) for z in ("root","middle","last"))
    if any(x.shape!=sh or not np.isfinite(x).all() for x,sh in ((r,(R,)),(m,(len(leaf),)),(y,leaf.shape))):
        return dict(passed=False,objective=0.)
    den=int(a["wmid"].sum())*int(a["wlast"][0].sum());integrality=max(abs(q-np.rint(q)).max() for q in (r,m,y))
    err=max(-r.min(),-m.min(),-y.min(),abs(r.sum()-1),integrality)
    tails=(y.sum(axis=2)-m[:,None]);err=max(err,abs(tails).max())
    expected=0.;next_=0;exactr=np.zeros(R,dtype=np.int64)
    for i,j,count in parents:
        block=slice(next_,next_+count);next_+=count
        weights=a["wlast"][j].astype(np.int64);err=max(err,abs(m[block].sum()-r[i]))
        expected+=np.sum(y[block]*(leaf[block]-base)*weights[None,:,None])*int(a["wmid"][j])
        lower=np.min(leaf[block],axis=2).astype(np.int64)@weights
        exactr[i]+=int(a["wmid"][j])*int(lower.min()-base*weights.sum())
    optimum=int(exactr.min())
    return dict(passed=bool(err<1e-6),objective=float(expected/den),flow_violation=float(err),exact_Bellman_lower_numerator=optimum,
                exact_Bellman_denominator=den,exact_Bellman_optimum=optimum/den,deterministic_policy_integrality=float(integrality),
                proof_method="Enumerated admissible vehicle/rank choices in every physical state, then minimized exact integer expectations backward over the nonanticipative tree.")


def verify_optimal(d,a):
    if not isinstance(a,dict):a={n:a[n] for n in a.files}
    base,R,parents,middle=branches(d,a);z=np.zeros(R,dtype=np.int64);p=0
    for i,j,count in parents:
        vals=[]
        for _,state in middle[p:p+count]:
            best=terminal_costs(state,a["last"][j],a["capacity"]).min(axis=1)-base
            vals.append(int(best.astype(np.int64)@a["wlast"][j]))
        z[i]+=int(a["wmid"][j])*min(vals);p+=count
    return int(z.min())/(int(a["wmid"].sum())*int(a["wlast"][0].sum()))

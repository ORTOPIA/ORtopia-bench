"""Electric demand-responsive pickup routing, original per-departure objective."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    p=len(a['dest']);n=len(a['home']);nbase=a['dest'].max()+1
    minimum=sum(int(np.ceil(a['party'][a['dest']==j].sum()/d['capacity'])) for j in range(nbase))
    return dict(complete_non_tree_streets=bool(p>=4 and np.all(a['travel'][np.triu_indices(len(a['travel']),1)]>0)),
                selection_of_active_vehicles=bool(minimum<=(n-1)*d['trips']),
                required_competing_pickups=bool(all((a['dest']==j).sum()>=2 for j in range(nbase))),
                multi_trip_operations=bool(d['trips']>=2 and len(np.unique(a['home']))>1),
                load_sensitive_energy=bool(d['load_energy']>0 and d['battery']<d['empty_energy']*d['horizon']),
                nonconstant_requested_times=bool(np.ptp(a['due'])>0 and np.ptp(a['party'])>0))


def build(env,d,a):
    dest=a['dest'];p=len(dest);homes=a['home'];nk=len(homes);nd=int(dest.max()+1);nt=d['trips']
    H=d['horizon'];big=2*H+float(a['travel'].max())+2.;cap=d['capacity'];ec=d['battery'];theta=d['charge_rate']
    pos=0
    def alloc(shape):
        nonlocal pos
        n=int(np.prod(shape));pos+=n
        return np.arange(pos-n,pos,dtype='i4').reshape(shape)
    arrival,delay,late=alloc(p),alloc(p),alloc(p)
    active,begin,end,charge,deficit,h=(alloc((nk,nt)) for _ in range(6))
    face=alloc((nk,nt,nd));z=alloc((nk,nt,p))
    rr=[];cc=[];vv=[];rhs=[];sg=[];row0=0
    def add(n,sign,b,terms):
        nonlocal row0
        for row,col,val in terms:
            r,c,v=np.broadcast_arrays(row,col,val)
            rr.append(row0+r.ravel());cc.append(c.ravel());vv.append(v.ravel())
        rhs.append(np.broadcast_to(b,n));sg.append(np.full(n,sign));row0+=n
    def one(sign,b,terms):
        add(1,sign,b,[(0,c,v) for c,v in terms])
    ix=np.arange(p,dtype='i4');dd=np.arange(nd,dtype='i4')
    add(p,b'>',-a['due'],[(ix,delay,1.),(ix,arrival,-1.)])
    add(p,b'>',a['due'],[(ix,delay,1.),(ix,arrival,1.)])
    add(p,b'<',2*H-a['due'],[(ix,delay,1.),(ix,arrival,-1.),(ix,late,2*H)])
    add(p,b'<',a['due'],[(ix,delay,1.),(ix,arrival,1.),(ix,late,-2*H)])
    add(p,b'=',1.,[(ix[None,None,:],z,1.)])
    left,right=np.nonzero((dest[:,None]==dest[None,:]) & ~np.eye(p,dtype=bool))
    blocks=[]
    for k in range(nk):
        per=[]
        for i in range(nt):
            start_depot=np.array([homes[k]]) if i==0 else dd
            src=np.r_[np.repeat(start_depot+p,p),left,ix].astype('i4')
            dst=np.r_[np.tile(ix,len(start_depot)),right,p+dest].astype('i4')
            arcs=alloc(len(src));flightload=alloc(len(left)+p)
            travels=a['travel'][src,dst];e=np.arange(len(src),dtype='i4')
            out=src<p;inc=dst<p;first=~out;last=~inc
            per.append((src,dst,arcs,flightload,travels))
            # All passengers in one dispatch have one original destination.
            add(p,b'=',0.,[(dst[inc],arcs[inc],1.),(ix,z[k,i],-1.)])
            add(p,b'=',0.,[(src[out],arcs[out],1.),(ix,z[k,i],-1.)])
            add(p,b'<',0.,[(ix,z[k,i],1.),(ix,face[k,i,dest],-1.)])
            one(b'=',0.,[(active[k,i],-1.),(arcs[first],1.)])
            one(b'=',0.,[(active[k,i],-1.),(face[k,i],1.)])
            add(nd,b'=',0.,[(dst[last]-p,arcs[last],1.),(dd,face[k,i],-1.)])
            if i:
                add(nd,b'<',0.,[(src[first]-p,arcs[first],1.),(dd,face[k,i-1],-1.)])
                one(b'<',0.,[(active[k,i],1.),(active[k,i-1],-1.)])
            one(b'<',0.,[(z[k,i],a['party']),(active[k,i],-cap)])
            # Positive travel and the selected-arc time equalities imply the
            # original acyclic route order constraints. The same request is
            # never selected in two trips.
            ta=np.full(len(src),begin[k,i],dtype='i4');ta[out]=arrival[src[out]]
            tb=np.full(len(src),end[k,i],dtype='i4');tb[inc]=arrival[dst[inc]]
            add(len(src),b'>',travels-big,[(e,tb,1.),(e,ta,-1.),(e,arcs,-big)])
            add(len(src),b'<',travels+big,[(e,tb,1.),(e,ta,-1.),(e,arcs,big)])
            one(b'=',0.,[(end[k,i],1.),(begin[k,i],-1.),(arcs,-travels)])
            loc=np.arange(len(flightload),dtype='i4')
            inner=dst[out]<p
            add(len(flightload),b'<',0.,[(loc,flightload,1.),(loc,arcs[out],-cap)])
            add(p,b'=',0.,[(src[out],flightload,1.),(dst[out][inner],flightload[inner],-1.),
                            (ix,z[k,i],-a['party'])])
            eq=[(deficit[k,i],1.),(charge[k,i],theta),(arcs,-d['empty_energy']*travels),
                (flightload,-d['load_energy']*travels[out])]
            if i:
                eq.append((deficit[k,i-1],-1.))
            one(b'=',0.,eq)
            one(b'<',ec,[(deficit[k,i],1.),(charge[k,i],theta)])
            if i+1<nt:
                # Charging after the final operated trip is dominated by zero
                # charge, since the source specifies no terminal energy target.
                one(b'<',0.,[(charge[k,i],theta),(active[k,i+1],-ec)])
            # deficit after charging is the next departure deficit. Original
            # 21-23 permit extra waiting only within one charger-minute of full.
            one(b'<',ec+theta,[(deficit[k,i],1.),(h[k,i],ec)])
            one(b'>',theta,[(deficit[k,i],1.),(h[k,i],theta)])
            if i:
                clock=[(begin[k,i],1.),(end[k,i-1],-1.),(charge[k,i-1],-1.)]
                one(b'>',0.,clock)
                one(b'<',0.,clock+[(h[k,i-1],-H)])
        blocks.append(per)
    mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(row0,pos)).tocsc()
    del rr,cc,vv
    cost=np.zeros(pos);cost[active]=d['trip_cost'];cost[active[:,0]]+=d['vehicle_cost']
    cost[delay]=d['deviation_cost']*a['party'];cost[charge]=d['charge_cost']
    types=np.full(pos,b'C')
    for family in (active,h,face,z,late):types[family]=b'B'
    for per in blocks:
        for _,_,arcs,_,times in per:
            types[arcs]=b'B';cost[arcs]=d['travel_cost']*times
    ub=np.full(pos,np.inf);ub[begin]=ub[end]=ub[arrival]=H;ub[charge[:,-1]]=0.
    model=csc_model(env,mat,cost,np.concatenate(sg),np.concatenate(rhs),types,ub=ub)
    model.Params.Method=1;model.Params.NodeMethod=1
    def read(raw):
        order=np.full((nk,nt,p),-1,dtype='i4')
        for k,per in enumerate(blocks):
            for i,(src,dst,arcs,_,_) in enumerate(per):
                taken=raw[arcs]>.5
                if not taken.any():continue
                nxt=dict(zip(src[taken].tolist(),dst[taken].tolist()))
                first=src[taken&(src>=p)]
                if len(first)!=1:raise ValueError('Invalid dispatch origin')
                seen=set();cur=nxt[int(first[0])]
                while cur<p and cur not in seen:
                    order[k,i,len(seen)]=cur;seen.add(cur);cur=nxt[cur]
                if cur<p or len(seen)+1!=taken.sum():raise ValueError('Invalid dispatch path')
        return dict(routes=order,start=raw[begin],charge=raw[charge])
    return model,None,read


def verify(d,a,s):
    tol=3e-5
    seen=set();cost=0.;ok=True;p=len(a['dest']);theta=d['charge_rate']
    for k,menu in enumerate(s['routes']):
        port=p+a['home'][k];deficit=0.;ready=0.;previous_active=True
        count=0
        for i,route in enumerate(menu):
            valid=route[route>=0]
            start=s['start'][k,i];c=s['charge'][k,i]
            if not np.isfinite(start+c) or start<ready-tol or c<-tol:
                return dict(passed=False,objective=0.)
            if i and start>ready+tol and deficit>theta+tol:ok=False
            if not len(valid):
                if abs(c)>tol:ok=False
                previous_active=False;ready=start
                continue
            if not previous_active or any(x in seen or x>=p for x in valid) or len(set(valid))!=len(valid):
                return dict(passed=False,objective=0.)
            end=p+a['dest'][valid[0]]
            if any(p+a['dest'][x]!=end for x in valid):ok=False
            load=0;now=start;energy=0.;count+=1
            for nxt in [*valid,end]:
                t=a['travel'][port,nxt];now+=t
                energy+=t*(d['empty_energy']+d['load_energy']*load)
                cost+=d['travel_cost']*t;port=nxt
                if nxt<p:
                    load+=a['party'][nxt]
                    cost+=d['deviation_cost']*a['party'][nxt]*abs(now-a['due'][nxt]);seen.add(nxt)
            deficit+=energy
            ok &= bool(load<=d['capacity'] and now<=d['horizon']+tol and deficit<=d['battery']+tol)
            deficit-=theta*c;ready=now+c
            ok &= deficit>=-tol
            cost+=d['trip_cost']+d['charge_cost']*c
        if count:cost+=d['vehicle_cost']
    return dict(passed=bool(ok and len(seen)==p),objective=float(cost))

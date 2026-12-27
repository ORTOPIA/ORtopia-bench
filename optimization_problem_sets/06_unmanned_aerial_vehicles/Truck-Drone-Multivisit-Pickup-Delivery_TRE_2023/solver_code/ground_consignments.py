def memory_settings():
    """Reserve 20% of currently available physical and commit memory for other allocations."""
    import os
    if os.name == 'nt':
        import ctypes
        class Status(ctypes.Structure):
            _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32)] + [(name,ctypes.c_uint64) for name in
                       ('total_physical','available_physical','total_commit','available_commit','total_virtual','available_virtual','reserved')]
        status=Status();status.length=ctypes.sizeof(Status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        physical,commit=status.available_physical,status.available_commit
    else:
        import psutil
        physical=psutil.virtual_memory().available
        commit=physical+psutil.swap_memory().free
    usable=min(physical,commit)/1e9
    if usable<1.0:
        raise MemoryError('Less than 1 GB available for this model and the host')
    limit=0.80*usable
    return dict(available_physical_gb=physical/1e9,available_commit_gb=commit/1e9,
                soft_mem_limit_gb=limit,reserve_fraction=0.20)

"""Ground-only consignments in the commercial pickup and delivery templates."""

def consign_expand(template,n,rng):
    import copy
    import numpy as np
    raw=copy.deepcopy(template);inst=raw["instance_data"];customers=inst["customers"]
    base=len(customers);sites=[i for i,c in enumerate(customers) if c["truck_only"]]
    if n<base or not sites:raise ValueError("Expected a truck-only source district and a size at least the source population")
    # Each original district keeps its total delivered weight. New addresses
    # are independent ground-only consignments, served by the same depot and
    # fleet. The source aerial-eligible requests and vehicle data are intact.
    parts={i:[i] for i in sites}
    for j in range(base,n):
        i=sites[(j-base)%len(sites)];origin=customers[i];c=copy.deepcopy(origin)
        c.update(id=j+1,x_coordinate=round(origin["x_coordinate"]+rng.uniform(-.35,.35),6),
                 y_coordinate=round(origin["y_coordinate"]+rng.uniform(-.35,.35),6))
        customers.append(c);parts[i].append(j)
    for i,group in parts.items():
        weights=np.asarray([rng.uniform(.7,1.3) for _ in group]);orig=template["instance_data"]["customers"][i]["d_i_truck_only"]
        weights*=orig/weights.sum()
        for idx,val in zip(group,weights):customers[idx]["d_i_truck_only"]=float(val)
    raw["ground_consignments"]={"template_customers":base,"districts":[[k+1,[j+1 for j in values]] for k,values in parts.items()],
        "sampling":"Separate ground delivery addresses in each original truck-only district, with its original total demand and the same shared vehicle pairs."}
    return raw


def consign_axes(data):
    import numpy as np
    inst=data["instance_data"];cs=inst["customers"];n=len(cs);K=inst["num_vehicle_pairs"];V=n+2;sp=data["vehicle_and_drone_specifications"]
    truck,air,tp=({k:v["value"] for k,v in sp[p].items() if isinstance(v,dict) and "value" in v} for p in ("truck","drone","time_parameters"))
    q=truck["Q"];wc=air["W"];dd=np.array([0,*[c["d_i_truck_only"] if c["truck_only"] else c["d_i"] for c in cs],0.])
    pp=np.array([0,*[0. if c["truck_only"] else c["p_i"] for c in cs],0.])
    eligible=np.array([False,*[not c["truck_only"] and c["d_i"]<=wc and c["p_i"]<=wc for c in cs],False]);eds=np.flatnonzero(eligible);cc=np.arange(1,n+1)
    coords=np.array([(c["x_coordinate"],c["y_coordinate"]) for c in [inst["depot"],*cs,inst["depot"]]],float)
    src,dst=np.nonzero((np.arange(V)[:,None]!=np.arange(V))&(np.arange(V)[:,None]<V-1)&(np.arange(V)>0))
    ar=np.full((V,V),-1,np.int32);ar[src,dst]=np.arange(len(src))
    diff=coords[src]-coords[dst];eucl=np.sqrt((diff**2).sum(1));dist=abs(diff).sum(1)
    # c4a and c5d/e imply that a departure from a truck-only customer
    # uses a served truck node. Then c5f forbids an x2 arrival at another
    # truck-only customer. The same argument holds at the start depot.
    live=eligible[src]|eligible[dst]|(dst==V-1)
    active=np.flatnonzero(live);ai=src[active];aj=dst[active]
    amap=np.full(len(src),-1,np.int32);amap[active]=np.arange(len(active))
    service=tp["u_i_delivery"]*(dd>0)+tp["u_i_pickup"]*(pp>0)
    service2=tp["u_prime_i_delivery"]*(dd>0)+tp["u_prime_i_pickup"]*(pp>0)
    return dict(n=n,K=K,V=V,A=len(src),B=len(active),i=src,j=dst,ar=ar,live=live,active=active,ai=ai,aj=aj,amap=amap,
                cc=cc,eds=eds,eligible=eligible,dd=dd,pp=pp,coords=coords,eucl=eucl,dist=dist,
                vT=truck["v_T"],cT=truck["c_T"],c0=truck["c_0"],Q=q,W=wc,P=air["P"],E=air["E"],
                alpha=air["alpha"],w0=air["w_0"],cf=air["c_F"],M=float(data["common_M"]),Menergy=air["alpha"]*(air["w_0"]+wc)*eucl.max(),
                br=tp["BR"],service=service,service2=service2)


def consign_layout(b):
    import numpy as np
    K,V,n,A,B=b["K"],b["V"],b["n"],b["A"],b["B"];idx={};offset=0
    for name,q in [("x0",A),("x1",A),("x2",B),("earc",B),("flight_time",B),
                   *[(x,V) for x in ("s1","s1p","s2","s2p","enode","wpay","wdpay","vload")],
                   *[(x,n) for x in ("z1","z2","thov","tind","lmtz","thz1")],
                   *[(x,V) for x in ("fromE","toE")],("depot_product",1),
                   *[(x,n) for x in ("pred","ground0in","ground1in")],
                   *[(x,n+1-len(b["eds"])) for x in ("pmax","pmin","smax","smin")],("cost",1)]:
        idx[name]=np.arange(offset,offset+K*q,dtype=np.int32).reshape(K,q);offset+=K*q
    idx["total"]=np.array([offset],np.int32)
    return idx,offset+1


def consign_ground_plan(b):
    import numpy as np
    n,K,V=b["n"],b["K"],b["V"];dd=b["dd"];pp=b["pp"];cap=b["Q"];dist=np.full((V,V),np.inf)
    dist[b["i"],b["j"]]=b["dist"];routes=[];nodes=set(range(1,n+1))
    # Restrict this starter to ground service. The native optimizer retains
    # all vehicle types and may reassign any eligible original customer.
    for k in range(K):
        if not nodes:routes.append([]);continue
        rr=[];prev=0;amount=0.
        if sum(dd[j] for j in nodes)<=cap+1e-8 and sum(pp[j] for j in nodes)<=cap+1e-8:
            rr=list(nodes)
        else:
            for node in sorted(nodes,key=lambda j:(dd[j]-pp[j],j),reverse=True):
                if amount+max(dd[node],pp[node])<=cap+1e-8:
                    rr.append(node);amount+=max(dd[node],pp[node])
        if k==K-1 and len(rr)<len(nodes):raise ValueError("Source truck capacity cannot carry the allocated consignments")
        if not rr:raise ValueError("A consignment exceeds source truck capacity")
        todo=set(rr);route=[];load=sum(dd[j] for j in rr)
        while todo:
            feasible=[j for j in todo if load+pp[j]-dd[j]<=cap+1e-8]
            j=min(feasible,key=lambda t:(dist[prev,t],t));route.append(j);todo.remove(j);prev=j;load+=pp[j]-dd[j]
        # Symmetric truck travel permits exact two-edge improvements.
        path=[0,*route,V-1]
        for _ in range(n):
            best=-1e-8;move=None;middle=np.asarray(path)
            for i in range(1,len(path)-2):
                z=np.arange(i+1,len(path)-1)
                changes=dist[path[i-1],middle[z]]+dist[path[i],middle[z+1]]-dist[path[i-1],path[i]]-dist[middle[z],middle[z+1]]
                improving=np.flatnonzero(changes<best)
                for pos in improving[np.argsort(changes[improving])]:
                    end=int(z[pos]);q=middle[1:].copy();q[i-1:end]=q[i-1:end][::-1]
                    profile=dd[rr].sum()+np.cumsum(pp[q]-dd[q])
                    if profile.max(initial=0)<=cap+1e-8:
                        best=changes[pos];move=(i,end);break
            if move is None:break
            i,z=move;path[i:z+1]=reversed(path[i:z+1])
        routes.append(path[1:-1]);nodes-=set(rr)
    if nodes:raise ValueError("Incomplete ground reference")
    return routes


def consign_template_start(b,base,values):
    """Insert new ground addresses on the stored template's shared ground legs."""
    import numpy as np
    K,n,V=b["K"],b["n"],b["V"];ix,_=consign_layout(b)
    start={key:np.zeros(ix[key].shape) for key in ("x0","x1","x2","z1","z2")}
    chains=[]
    def mapped(node):return V-1 if node==base+1 else node
    for k in range(K):
        for i in range(base+1):
            for j in range(1,base+2):
                if i==j:continue
                a,z=mapped(i),mapped(j);arc=b["ar"][a,z]
                for key in ("x0","x1","x2"):
                    if values[f"{key}[{k},{i},{j}]"]<.5:continue
                    selected=b["amap"][arc] if key=="x2" else arc
                    if selected<0:raise ValueError("Original reference selected a forbidden template arc")
                    start[key][k,selected]=1
                    if key=="x0" and (i,j)!=(0,base+1):chains.append([k,a,z])
        for key in ("z1","z2"):
            start[key][k,:base]=[values[f"{key}[{k},{j}]"]>.5 for j in range(1,base+1)]
    if not chains:return None
    coords=b["coords"];distance=np.abs(coords[:,None]-coords).sum(2)
    origin=np.array([a for k,a,z in chains]);dest=np.array([z for k,a,z in chains])
    blocks=[[] for _ in chains]
    for node in range(base+1,n+1):
        detour=distance[origin,node]+distance[node,dest]-distance[origin,dest]
        # Break Manhattan ties using distance to the two old endpoints.
        choice=int(np.argmin(detour+1e-7*np.minimum(distance[origin,node],distance[node,dest])))
        blocks[choice].append(node)
    for (k,origin,dest),customers in zip(chains,blocks):
        if not customers:continue
        path=[origin];available=set(customers)
        while available:
            node=min(available,key=lambda x:(distance[path[-1],x],x))
            available.remove(node);path.append(node)
        path.append(dest)
        for _ in range(len(path)):
            current=np.asarray(path);best=-1e-8;chosen=None
            for i in range(1,len(path)-2):
                z=np.arange(i+1,len(path)-1)
                delta=distance[path[i-1],current[z]]+distance[path[i],current[z+1]]-distance[path[i-1],path[i]]-distance[current[z],current[z+1]]
                j=int(delta.argmin())
                if delta[j]<best:best=delta[j];chosen=(i,int(z[j]))
            if not chosen:break
            i,z=chosen;path[i:z+1]=reversed(path[i:z+1])
        start["x0"][k,b["ar"][origin,dest]]=0
        start["x0"][k,b["ar"][path[:-1],path[1:]]]=1;start["z1"][k,np.asarray(customers)-1]=1
    return start


def consign_point(b,routes):
    import numpy as np
    ids,_=consign_layout(b);v={k:np.zeros(a.shape) for k,a in ids.items()}
    K,V=b["K"],b["V"];v["lmtz"][:]=1
    for k,rr in enumerate(routes):
        path=[0,*rr,V-1];load=sum(b["dd"][j] for j in rr);v["vload"][k,0]=load;clock=0.
        for position,(i,j) in enumerate(zip(path,path[1:]),1):
            arc=b["ar"][i,j];v["x0"][k,arc]=1
            clock+=b["dist"][arc]/b["vT"]
            v["s1"][k,j]=v["s2"][k,j]=clock
            if j!=V-1:
                v["z1"][k,j-1]=1;load+=b["pp"][j]-b["dd"][j]
                v["vload"][k,j]=max(0,load);v["lmtz"][k,j-1]=position
                clock+=b["service"][j]
            v["s1p"][k,j]=v["s2p"][k,j]=clock
    return consign_derive(b,v)


def consign_derive(b,v):
    import numpy as np
    K,n,V=b["K"],b["n"],b["V"];i,j=b["ai"],b["aj"];eligible=b["eligible"];ii=eligible[i];jj=eligible[j]
    x=v["x2"]
    v["fromE"]=np.stack([np.bincount(j[ii],weights=r[ii],minlength=V) for r in x])
    v["toE"]=np.stack([np.bincount(i[jj],weights=r[jj],minlength=V) for r in x])
    v["depot_product"]=(v["wpay"][:,0]*v["toE"][:,0])[:,None]
    ss,hh=b["i"],b["j"];to_customer=(hh>=1)&(hh<=n);sj=hh[to_customer]-1
    v["ground0in"]=np.stack([np.bincount(sj,weights=r[to_customer],minlength=n) for r in v["x0"]])
    v["ground1in"]=np.stack([np.bincount(sj,weights=r[to_customer],minlength=n) for r in v["x1"]])
    v["pred"]=np.zeros((K,n))
    for k in range(K):
        take=to_customer & (v["x0"][k]+v["x1"][k]>.5);v["pred"][k,hh[take]-1]=v["vload"][k,ss[take]]
    stations=np.r_[0,b["cc"][~eligible[b["cc"]]]];depart=v["s2p"][:,stations]
    for tag,fn in (("max",np.maximum),("min",np.minimum)):
        v["p"+tag]=fn.accumulate(depart,axis=1);v["s"+tag]=fn.accumulate(depart[:,::-1],axis=1)[:,::-1]
    costs=(v["x0"]+v["x1"])@b["dist"]*b["cT"]+v["earc"].sum(1)*b["cf"]+b["cf"]*b["P"]*(v["thov"].sum(1)+v["z2"]@b["service2"][1:V-1])+b["c0"]*(1-v["x0"][:,b["ar"][0,V-1]])
    v["cost"]=costs[:,None];v["total"]=np.array([costs.sum()])
    return v


def consign_rows(b,d,emit,exact=False):
    """Stream the source inequalities. The exact validator expands every c14d/e index."""
    import numpy as np
    K,n,V,A,B=b["K"],b["n"],b["V"],b["A"],b["B"];M=b["M"];W=b["W"];E=b["E"];P=b["P"];Q=b["Q"]
    i,j=b["i"],b["j"];ai,aj=b["ai"],b["aj"];N=b["cc"];D=b["eds"];mask=b["eligible"];active=b["active"]
    a=np.arange(A);da=np.arange(B);v0,v1=0,V-1;h=W;pair=b["ar"];f=M;rows=0
    # Each term specifies variable columns, their multipliers, and
    # optionally the destination row of a sparse summation.
    def row(name,num,rhs,sense,*terms):
        nonlocal rows
        emit(name,num,rhs,sense,terms);rows+=num
    core=a[(i!=0)|(j!=v1)];where=np.full(A,-1,np.int32);where[core]=np.arange(len(core))
    live=b["active"];line=where[live];used=line>=0
    row("c3",len(core),1,"<",*[(d[name][k,core],1) for name in ("x0","x1") for k in range(K)],
        *[(d["x2"][k,used],1,line[used]) for k in range(K)])
    row("c5b",n,1,"=",*[(d[s][k],1) for k in range(K) for s in ("z1","z2")])
    nd=N[~mask[N]]
    row("c5c",len(nd),1,"=",*[(d["z1"][k,nd-1],1) for k in range(K)])
    for label,ax in (("c6a",ai),("c6b",aj)):
        good=(ax>=1)&(ax<=n)
        row(label,n,1,"<",*[(d["x2"][k,good],1,ax[good]-1) for k in range(K)])
    if K>1:row("sym",K-1,0,"<",(d["x0"][:-1,pair[0,v1]],1),(d["x0"][1:,pair[0,v1]],-1))
    for k in range(K):
        x,y,z,e,t,arr,dep,ar2,de2,ene,wp,wd,vol,z1,z2,th,bi,lm,prod,fr,to,cp,pred,g0,g1,fee=[d[s][k] for s in (
                "x0","x1","x2","earc","flight_time","s1","s1p","s2","s2p","enode","wpay","wdpay","vload","z1","z2","thov","tind","lmtz","thz1","fromE","toE","depot_product","pred","ground0in","ground1in","cost")]
        def one(name,rhs,sense,*terms):
            row(name,1,rhs,sense,*[(idx,cf,np.zeros(np.asarray(idx).size,dtype=int)) for idx,cf in terms])
        for name,tail,short in (("dep",i==0,ai==0),("ret",j==v1,aj==v1)):
            one("c2a_"+name,1,"=",(x[tail],1),(y[tail],1))
            one("c2b_"+name,1,"=",(x[tail],1),(z[short],1))
        inc=(j>=1)&(j<=n);out=(i>=1)&(i<=n);di=(aj>=1)&(aj<=n);do=(ai>=1)&(ai<=n)
        srcN=i[out]-1;dstN=j[inc]-1;srcD=ai[do]-1;dstD=aj[di]-1
        row("c4a_in",n,0,"=",(x[inc],1,dstN),(y[inc],1,dstN),(z1,-1))
        row("c4a_out",n,0,"=",(x[out],1,srcN),(y[out],1,srcN),(z1,-1))
        row("c4b",n,0,"=",(x[inc],1,dstN),(z[di],1,dstD),(x[out],-1,srcN),(z[do],-1,srcD))
        origin=np.arange(V);oc=np.full(V,-1,int);oc[D]=np.arange(len(D));ix=mask[ai];jx=mask[aj]
        row("c5a",len(D),0,"<",(z2[D-1],2),(z[ix],-1,oc[ai[ix]]),(z[jx],-1,oc[aj[jx]]))
        row("c5c_z2",len(nd),0,"=",(z2[nd-1],1))
        row("c5d",n,0,">",(z1,1),(z2,1),(z[do],-1,srcD))
        row("c5e",n,0,">",(z1,1),(z2,1),(z[di],-1,dstD))
        # The ground outflow in c5f equals 1 at the depot and z1 at a
        # customer by c2a and c4a. If x2=0 the row is then redundant.
        initial=(ai==0)&di;middle=(ai!=0)&di
        row("c5f_depot",int(initial.sum()),0,">",(z2[aj[initial]-1],1),(z[initial],-1))
        row("c5f_node",int(middle.sum()),-1,">",(z2[aj[middle]-1],1),(z[middle],-1),(z1[ai[middle]-1],-1))
        row("from_eligible",V,0,"=",(fr,1),(z[ix],-1,aj[ix]))
        row("to_eligible",V,0,"=",(to,1),(z[jx],-1,ai[jx]))
        row("source_flight_time",B,0,"=",(t,1),(e,-1/P))
        if not exact:
            if b["Q"]+b["dd"].max()+b["pp"].max()+b["W"]>=M:raise ValueError("Inactive original truck-load rows need a sufficiently large source M")
            row("ground0in",n,0,"=",(g0,1),(x[inc],-1,dstN))
            row("ground1in",n,0,"=",(g1,1),(y[inc],-1,dstN))
            # For a ground visit the unique incoming truck arc chooses
            # the predecessor's load. Every other original predecessor
            # row has a slack of at least M, exceeding the load domain.
            # This retains each eligible return predecessor separately.
            net=b["pp"][N]-b["dd"][N];ii=ix&di;hh=aj[ii];ss=ai[ii];nn=len(hh)
            for sign,sense,tag in ((1,">","L"),(-1,"<","U")):
                F=sign*M;base=((vol[N],1),(pred,-1))
                row("c14b"+tag,n,net-F,sense,*base,(fr[N],F),(to[N],F),(g0,-F),(g1,-F))
                row("c14c"+tag,n,net-2*F,sense,*base,(wp[N],1),(fr[N],F),(to[N],-F),(g0,-F))
                coupling=((vol[hh],1),(pred[hh-1],-1),(wp[ss],-1),(z[ii],-F))
                row("c14d"+tag,nn,net[hh-1]-2*F,sense,*coupling,(to[hh],F),(g1[hh-1],-F))
                row("c14e"+tag,nn,net[hh-1]-3*F,sense,*coupling,(wp[hh],1),(to[hh],-F),(g0[hh-1],-F),(g1[hh-1],-F))
            st=np.r_[0,nd];count=len(st)
            for tag,sign in (("max",1),("min",-1)):
                prec=d["p"+tag][k];suf=d["s"+tag][k]
                row("prefix_state",count,0,">",(prec,sign),(de2[st],-sign))
                row("suffix_state",count,0,">",(suf,sign),(de2[st],-sign))
                row("prefix_link",count-1,0,">",(prec[1:],sign),(prec[:-1],-sign))
                row("suffix_link",count-1,0,">",(suf[:-1],sign),(suf[1:],-sign))
                row("inactive_previous",count-1,-M,">",(ar2[st[1:]],sign),(prec[:-1],-sign))
                row("inactive_next",count-2,-M,">",(ar2[st[1:-1]],sign),(suf[2:],-sign))
        # Keep original inactive C7c bounds on state differences even for
        # pairs of ground-only addresses, where x2/energy/time are zero.
        for pos in range(0,A,65536):
            aa=a[pos:pos+65536];s=i[aa];h=j[aa];travel=b["dist"][aa]/b["vT"];size=len(aa)
            row("c7aL",size,travel-M,">",(arr[h],1),(dep[s],-1),(x[aa],-M),(y[aa],-M))
            row("c7aU",size,travel+M,"<",(arr[h],1),(dep[s],-1),(x[aa],M),(y[aa],M))
            q=b["amap"][aa];ok=q>=0;rr=np.flatnonzero(ok)
            if exact:
                row("c7cL",size,-M,">",(ar2[h],1),(de2[s],-1),(t[q[ok]],-1,rr),(z[q[ok]],-M,rr))
                row("c7cU",size,M,"<",(ar2[h],1),(de2[s],-1),(t[q[ok]],-1,rr),(z[q[ok]],M,rr))
            else:
                row("c7cL",len(rr),-M,">",(ar2[h[ok]],1),(de2[s[ok]],-1),(t[q[ok]],-1),(z[q[ok]],-M))
                row("c7cU",len(rr),M,"<",(ar2[h[ok]],1),(de2[s[ok]],-1),(t[q[ok]],-1),(z[q[ok]],M))
            go=h<=n;bb=aa[go];orig=s[go];dest=h[go];nn=len(bb);load=b["pp"][dest]-b["dd"][dest]
            for sign,sense,tag in ((1,">","L"),(-1,"<","U")):
                F=sign*M
                base=((vol[dest],1),(vol[orig],-1))
                if not exact:
                    row("predecessor_load",nn,-sign*Q,sense,(pred[dest-1],1),(vol[orig],-1),(x[bb],-sign*Q),(y[bb],-sign*Q))
                else:
                    row("c14b"+tag,nn,load-F,sense,*base,(fr[dest],F),(to[dest],F),(x[bb],-F),(y[bb],-F))
                    row("c14c"+tag,nn,load-2*F,sense,*base,(wp[dest],1),(fr[dest],F),(to[dest],-F),(x[bb],-F))
                    for ip in D:
                        ok2=dest!=ip;od=orig[ok2];hd=dest[ok2];bb2=bb[ok2];l2=load[ok2];n2=len(l2);zret=z[b["amap"][pair[ip,hd]]]
                        common=((vol[hd],1),(vol[od],-1),(wp[ip],-1),(zret,-F))
                        row("c14d"+tag,n2,l2-2*F,sense,*common,(to[hd],F),(y[bb2],-F))
                        row("c14e"+tag,n2,l2-3*F,sense,*common,(wp[hd],1),(to[hd],-F),(x[bb2],-F),(y[bb2],-F))
            inside=(s>=1)&(s<=n)&(h<=n)
            row("mtz",int(inside.sum()),-n,">",(lm[h[inside]-1],1),(lm[s[inside]-1],-1),
                (x[aa[inside]],-(n+1)),(y[aa[inside]],-(n+1)))
        row("c7b",n,0,">",(dep[N],1),(arr[N],-1),(z1,-b["service"][N]),(fr[N],-b["br"]))
        for F,sense,tag in ((M,">","L"),(-M,"<","U")):
            row("c7d"+tag,len(D),b["service2"][D]-F,sense,(de2[D],1),(ar2[D],-1),(z2[D-1],-F))
        row("c7e",n,b["br"]-3*M,">",(de2[N],1),(ar2[N],-1),(y[inc],-M,dstN),(fr[N],-M),(to[N],-M))
        row("c7f",n,-3*M,">",(ar2[N],1),(de2[N],-1),(x[inc],-M,dstN),(fr[N],-M),(to[N],-M))
        one("c7g_depot",-M,">",(dep[0],1),(de2[0],-1),(to[0],-M))
        row("c7g",n,-2*M,">",(dep[N],1),(de2[N],-1),(z1,-M),(to[N],-M))
        row("c7h",n,-2*M,">",(de2[N],1),(arr[N],-1),(fr[N],-b["br"]),(z1,-M),(to[N],-M))
        row("c7i",n,b["br"]-2*M,">",(dep[N],1),(ar2[N],-1),(fr[N],-M),(z1,-M))
        coef=b["alpha"]*b["eucl"][active];fixed=coef*b["w0"];me=b["Menergy"]
        row("c8a",B,0,"<",(e,1),(z,-E))
        row("c8bL",B,fixed-me,">",(e,1),(wp[ai],-coef),(z,-me))
        row("c8bU",B,fixed,"<",(e,1),(wp[ai],-coef))
        row("c9a",n,0,"<",(th,1),(bi,-E/P))
        for tag,F,sense in (("1",M,">"),("2",-M,"<")):
            row("c9b"+tag,n,-M if tag=="1" else 0,sense,(arr[N],1),(ar2[N],-1),(bi,-M))
            row("c9c"+tag,n,-F,sense,(th,1),(arr[N],-1),(ar2[N],1),(bi,-F))
        row("lz1",n,0,"<",(prod,1),(z1,-E/P))
        row("lz2",n,0,"<",(prod,1),(th,-1))
        row("lz3",n,-E/P,">",(prod,1),(th,-1),(z1,-E/P))
        one("c10_depot",E,"<",(ene[0],1),(to[0],E))
        row("c10",n,2*E,"<",(ene[N],1),(z1,E),(to[N],E))
        take=jx;ss=ai[take];hh=aj[take];cnt=int(take.sum())
        row("c11",cnt,P*b["service2"][hh]-2*M,">",(ene[hh],1),(ene[ss],-1),(e[take],-1),(z[take],-M),(z2[hh-1],-M))
        ret=ix&di;ss=ai[ret];hh=aj[ret];cnt=int(ret.sum())
        row("c12",cnt,E+2*M,"<",(ene[ss],1),(e[ret],1),(prod[hh-1],P),(z[ret],M),(z1[hh-1],M))
        rt=ix&(aj==v1)
        row("c12_depot",int(rt.sum()),E+M,"<",(ene[ai[rt]],1),(e[rt],1),(z[rt],M))
        row("c13b",cnt,2*W,"<",(wd[ss],1),(z[ret],W),(z1[hh-1],W))
        row("c13b_depot",int(rt.sum()),W,"<",(wd[ai[rt]],1),(z[rt],W))
        for F,sense,tag in ((1,">","L"),(-1,"<","U")):
            one("c13a_depot"+tag,-F*W,sense,(wp[0],1),(wd[0],-1),(to[0],-F*W))
            row("c13a"+tag,n,-F*2*W,sense,(wp[N],1),(wd[N],-1),(z1,-F*W),(to[N],-F*W))
            ss=ai[take];hh=aj[take];nt=len(ss);f=F*M
            for nm,var,change in (("c13c",wd,-b["dd"][hh]),("c13d",wp,b["pp"][hh]-b["dd"][hh])):
                row(nm+tag,nt,change-2*f,sense,(var[hh],1),(var[ss],-1),(z[take],-f),(z2[hh-1],-f))
        leaving=(i==0)&(j<=n)
        one("c14a_ub",0,"<",(vol[0],1),(x[leaving],-Q),(y[leaving],-Q))
        one("depot_product1",0,"<",(cp,1),(wp[0],-1))
        one("depot_product2",0,"<",(cp,1),(to[0],-W))
        one("depot_product3",-W,">",(cp,1),(wp[0],-1),(to[0],-W))
        one("c14a_lb",0,">",(vol[0],1),(z1,-b["dd"][N]),(z2[D-1],-b["dd"][D]),(cp,1))
        ret=ix&di;ss=ai[ret];hh=aj[ret];nn=len(hh)
        row("c20a",n,1,"<",(x[pair[0,v1]],1),(z1,1))
        row("c20b",len(D),1,"<",(x[pair[0,v1]],1),(z2[D-1],1))
        one("cost",b["c0"],"=",(fee,1),(x,-b["cT"]*b["dist"]),(y,-b["cT"]*b["dist"]),
            (e,-b["cf"]),(z2[D-1],-b["cf"]*P*b["service2"][D]),(th,-b["cf"]*P),(x[pair[0,v1]],b["c0"]))
    row("cost_total",1,0,"=",(d["total"],1),(d["cost"].ravel(),-1,np.zeros(K,int)))
    return rows


def consign_ranges(b,ix,nv,lower=0.):
    import numpy as np
    lo=np.zeros(nv);hi=np.full(nv,np.inf);vt=np.full(nv,b'C');obj=np.zeros(nv)
    for k in ("x0","x1","x2","z1","z2","tind"):
        hi[ix[k]]=1;vt[ix[k]]=b'B'
    for k in ("enode",):hi[ix[k]]=b["E"]
    for k in ("wpay","wdpay"):hi[ix[k]]=b["W"]
    hi[ix["flight_time"]]=b["E"]/b["P"]
    hi[ix["vload"]]=b["Q"];lo[ix["lmtz"]]=1;hi[ix["lmtz"]]=b["n"]
    hi[ix["pred"]]=b["Q"];lo[ix["total"]]=lower-1e-8;obj[ix["total"]]=1
    return obj,lo,hi,vt


def consign_input_rows(b):
    n,k,a=b["n"],b["K"],b["A"];nd=len(b["eds"]);v=n+2;tn=n-nd
    # Source families, including source_flight_time and the original
    # quadratic initial-load row for every real vehicle.
    ret=k*nd*n
    per=(a+4+3*n+nd+tn+2*n+n*n+2*a+n+2*a+2*nd+n+n+(n+1)+n+n+3*a+
         5*n+3*n+(n+1)+n*nd+ret//k+2*(n+1)+ret//k+4*n*nd+2+4*n*n+
         4*nd*(n-1)*n+n+nd+n*(n-1))
    total=per*k+(a-1)+n+tn+2*n+k-1
    columns=k*(5*a+8*v+6*n)
    return int(columns),int(total)


def consign_verify(b,v,exact=True):
    import numpy as np
    ix,nv=consign_layout(b);cost,lo,hi,vt=consign_ranges(b,ix,nv)
    failed={};peak=0.;oracle=0;norm=0.
    def note(key,x):
        nonlocal peak
        if x>1e-5:failed[key]=max(x,failed.get(key,0))
        peak=max(peak,x)
    for k,ids in ix.items():
        ar=np.asarray(v[k])
        if ar.shape!=ids.shape or not np.isfinite(ar).all():raise ValueError("Nonfinite or incorrectly dimensioned "+k)
        note(k+"_lb",float(np.max(lo[ids]-ar,initial=0)));note(k+"_ub",float(np.max(ar-hi[ids],initial=0)))
        if k in ("x0","x1","x2","z1","z2","tind"):note(k+"_binary",float(abs(ar-np.rint(ar)).max(initial=0)))
    def compare(name,n,rhs,sense,terms):
        nonlocal oracle
        r=np.zeros(n)
        for val,coef,*mapping in terms:
            data=np.asarray(val)*coef
            if mapping:r+=np.bincount(mapping[0],weights=np.broadcast_to(data,np.shape(mapping[0])),minlength=n)
            else:r+=data
        diff=r-rhs
        note(name,float(np.max(abs(diff) if sense=="=" else diff if sense=="<" else -diff,initial=0)))
        oracle+=n
    consign_rows(b,v,compare,exact=exact)
    n,k=b["n"],b["K"];f=b["i"];t=b["j"];V=n+2
    for veh in range(k):
        edges=np.flatnonzero(v["x0"][veh]+v["x1"][veh]>.5);path={int(f[q]):int(t[q]) for q in edges}
        if len(path)!=len(edges):raise ValueError("Multiple ground successors")
        seen=set();cur=0
        while cur!=V-1:
            if cur in seen or cur not in path:raise ValueError("Disconnected ground service")
            seen.add(cur);cur=path[cur]
        if len(seen)!=len(edges):raise ValueError("Disconnected ground subtour")
        air_edges=np.flatnonzero(v["x2"][veh]>.5);air={int(b["ai"][q]):(int(b["aj"][q]),int(q)) for q in air_edges}
        if len(air)!=len(air_edges):raise ValueError("Multiple package successors")
        visited=set()
        for start in [0,*list(np.flatnonzero(v["z1"][veh]>.5)+1)]:
            if start not in air:continue
            cur=start;nodes={cur};energy=0.;mass=v["wpay"][veh,cur]
            while cur in air:
                dest,edge=air[cur]
                if edge in visited or (dest in nodes and dest!=start):raise ValueError("Disconnected package cycle")
                visited.add(edge);nodes.add(dest)
                energy+=b["alpha"]*(b["w0"]+mass)*b["eucl"][b["active"][edge]]
                if dest==V-1 or v["z1"][veh,dest-1]>.5:
                    if dest!=V-1:energy+=b["P"]*max(0.,v["s1"][veh,dest]-v["s2"][veh,dest])
                    break
                if v["z2"][veh,dest-1]<.5:raise ValueError("Unserved package visit")
                energy+=b["P"]*b["service2"][dest];mass+=b["pp"][dest]-b["dd"][dest]
                note("package_capacity",max(-mass,mass-b["W"]));cur=dest
            else:raise ValueError("Unfinished delivery")
            note("package_energy",energy-b["E"])
        if len(visited)!=len(air_edges):raise ValueError("Disconnected package arcs")
    original=consign_input_rows(b)
    return dict(passed=not failed,max_violation=peak,violations=failed,variables=original[0],constraints=original[1],
                exact_extrema_expansions=exact,checked_equalities_and_inequalities=oracle,objective_recomputed=float(v["total"][0]),
                method="Source-domain checks, shared fleet coverage, connected commercial routes, all source timing, load and carry equations including each individual c14d/e predecessor")


def consign_matrix(b,ix,nv):
    import numpy as np
    from scipy import sparse
    # Two passes populate CSC arrays directly. No dense global coefficient
    # table or pair of row-ordered and column-ordered full matrices exists.
    counts=np.zeros(nv,dtype=np.int64);nr=0
    def broadcast(n,t):
        slot,coef,*mapping=t
        rr=mapping[0] if mapping else np.arange(n,dtype=np.int32)
        rr,slot,weight=np.broadcast_arrays(rr,slot,coef)
        ok=weight!=0
        return rr[ok],slot[ok],weight[ok]
    def count(label,n,rhs,sense,terms):
        nonlocal nr
        for t in terms:
            rr,col,val=broadcast(n,t)
            if len(col):np.add.at(counts,col,1)
        nr+=n
    consign_rows(b,ix,count)
    indptr=np.r_[np.int64(0),np.cumsum(counts)]
    if indptr[-1]>=2**31:raise ValueError("Constraint matrix exceeds the selected sparse index range")
    indptr=indptr.astype(np.int32);pos=indptr[:-1].copy();nnz=int(indptr[-1])
    row=np.empty(nnz,np.int32);coef=np.empty(nnz);rhs_all=np.empty(nr);sense_all=np.empty(nr,'S1');offset=0
    def fill(label,n,rhs,sense,terms):
        nonlocal offset
        rhs_all[offset:offset+n]=rhs;sense_all[offset:offset+n]=sense
        for t in terms:
            rr,col,val=broadcast(n,t)
            if not len(col):continue
            # Each term may reference the same variable in many rows.
            if len(col)==1:
                at=pos[col];pos[col]+=1
            else:
                order=np.argsort(col,kind="stable");cc=col[order]
                distinct=np.r_[True,cc[1:]!=cc[:-1]]
                group=np.flatnonzero(distinct);first=cc[group]
                num=np.diff(np.r_[group,len(cc)])
                at=pos[cc]+np.arange(len(cc))-np.repeat(group,num)
                rr=rr[order];val=val[order];pos[first]+=num.astype(np.int32)
            row[at]=rr+offset;coef[at]=val
        offset+=n
    consign_rows(b,ix,fill)
    if offset!=nr or np.any(pos!=indptr[1:]):raise ValueError("Sparse matrix population mismatch")
    mat=sparse.csc_matrix((coef,row,indptr),shape=(nr,nv))
    mat.sum_duplicates();mat.eliminate_zeros()
    return mat,rhs_all,sense_all


def consign_lower(b,routes=None):
    import numpy as np
    from scipy.sparse.csgraph import minimum_spanning_tree
    ground=b["cc"][~b["eligible"][b["cc"]]]
    addr=b["coords"][[0,*ground]];d=np.abs(addr[:,None]-addr).sum(2)
    # Concatenate the fleet's closed truck paths at the depot. Dropping
    # unselected addresses cannot increase its Manhattan length.
    select=[0];near=d[0].copy()
    for _ in range(min(13,len(ground))):
        j=int(np.argmax(near))
        if near[j]<1e-10:break
        select.append(j);near=np.minimum(near,d[j])
    small=d[np.ix_(select,select)];nc=len(select)-1
    if nc:
        cost=np.full((1<<nc,nc),np.inf)
        for j in range(nc):cost[1<<j,j]=small[0,j+1]
        for mask in range(1,1<<nc):
            for j in range(nc):
                if mask>>j&1 and mask!=(1<<j):cost[mask,j]=np.min(cost[mask^(1<<j)]+small[1:,j+1])
        cycle=float(np.min(cost[-1]+small[0,1:]))
    else:cycle=0.
    minimum=max(cycle,float(minimum_spanning_tree(d).sum()),float(2*np.ptp(addr,axis=0).sum()))
    if len(ground)>20:
        # Held--Karp's 1-tree bound uses every compulsory address. Adding
        # vertex potentials changes each Hamiltonian cycle by exactly
        # 2*sum(potentials), allowing a rigorous bound at every iteration.
        positions={int(customer):j+1 for j,customer in enumerate(ground)}
        order=[0,*([positions[q] for route in routes for q in route if q in positions] if routes else range(1,len(addr))),0]
        upper=sum(d[a,z] for a,z in zip(order,order[1:]));pi=np.zeros(len(addr));scale=1.7;idle=0
        for _ in range(150):
            costs=d[1:,1:]+pi[1:,None]+pi[None,1:]
            shift=1.-costs.min();costs+=shift;np.fill_diagonal(costs,0.)
            tree=minimum_spanning_tree(costs).tocoo()
            root_costs=d[0,1:]+pi[0]+pi[1:];two=np.argpartition(root_costs,1)[:2]
            bound=float(tree.data.sum()-shift*len(tree.data)+root_costs[two].sum()-2*pi.sum())
            if bound>minimum+1e-8:minimum=bound;idle=0
            else:idle+=1
            deg=np.bincount(np.r_[tree.row,tree.col,two],minlength=len(addr)-1)
            violation=np.r_[0.,deg-2.]
            square=violation@violation
            if square==0 or upper<=minimum+1e-8:break
            if idle>=16:scale*=.62;idle=0
            pi+=scale*(upper-bound)/square*violation
    return b["c0"]+minimum*b["cT"]


def consign_nonfixed(b):
    import numpy as np
    n=b["n"];ground=b["cc"][~b["eligible"][b["cc"]]];other=b["eds"]
    # For each vehicle and each ordered pair of distinct ground-only
    # recipients, give it exactly those two recipients. The other vehicles
    # handle the remaining ground orders and original eligible orders by
    # truck. Reversing that two-customer path changes its selected arc.
    # The source fleet has three pairs, all of them active in this proof.
    cond=(b["K"]==3 and len(ground)>=3 and len(other)>=1 and not np.any(b["pp"][ground]) and
          b["dd"][ground].sum()<=b["Q"]+1e-8 and np.maximum(b["pp"][other],b["dd"][other]).sum()<=b["Q"]+1e-8 and
          (n+2)*b["dist"].max()/b["vT"]+b["service"].sum()+b["br"]<b["M"] and
          b["Q"]+b["dd"].max()+b["pp"].max()+b["W"]<b["M"])
    return b["K"]*len(ground)*(len(ground)-1) if cond else 0


def consign_pack(b,v):
    import numpy as np
    S=dict(arc_states="source_equalities")
    for mode in ("x0","x1","x2"):
        i,j=(b["ai"],b["aj"]) if mode=="x2" else (b["i"],b["j"])
        S[mode]=[np.column_stack((i[r>.5],j[r>.5])).astype(int).tolist() for r in v[mode]]
    for name in ("z1","z2","tind","thov","lmtz","thz1","s1","s1p","s2","s2p","enode","wpay","wdpay","vload"):
        S[name]=(np.rint(v[name]).astype(int) if name in ("z1","z2","tind") else v[name]).tolist()
    return S


def consign_unpack(b,sol):
    import numpy as np
    ix,_=consign_layout(b);v={};K,n=b["K"],b["n"];V=b["V"];plan=sol.get("parcel_plan");d=sol.get("decision_values",sol.get("variables"))
    component=("x0","x1","x2","earc","flight_time")
    if plan is not None:
        if plan["arc_states"]!="source_equalities":raise ValueError("Missing source arc equalities")
        for mode in ("x0","x1","x2"):
            routes=plan[mode]
            if len(routes)!=K:raise ValueError("Incorrect truck fleet dimension")
            vals=np.zeros(ix[mode].shape)
            for k,edges in enumerate(routes):
                if len(edges)>n+1:raise ValueError("Too many selected arcs")
                for edge in edges:
                    if len(edge)!=2 or any(type(q)!=int for q in edge):raise ValueError("Invalid arc index")
                    i,j=edge
                    if not (0<=i<V-1 and 1<=j<V and i!=j):raise ValueError("Missing source arc")
                    pos=b["ar"][i,j]
                    if mode=="x2":pos=b["amap"][pos]
                    if pos<0 or vals[k,pos]:raise ValueError("Duplicated or prohibited arc")
                    vals[k,pos]=1
            v[mode]=vals
        for name in ("z1","z2","tind","thov","lmtz","thz1","s1","s1p","s2","s2p","enode","wpay","wdpay","vload"):
            v[name]=np.asarray(plan[name],float)
            if v[name].shape!=ix[name].shape:raise ValueError("Incorrect dimension for "+name)
        v["earc"]=b["alpha"]*b["eucl"][b["active"]]*(b["w0"]+v["wpay"][:,b["ai"]])*v["x2"]
        v["flight_time"]=v["earc"]/b["P"]
    elif isinstance(d,dict):
        ii,jj=b["i"],b["j"]
        for mode in component:
            vals=np.asarray([[d[f"{mode}[{k},{i},{j}]"] for i,j in zip(ii,jj)] for k in range(K)],float)
            if mode not in ("x0","x1"):
                zeros=vals[:,~b["live"]]
                if not np.isfinite(zeros).all() or np.max(abs(zeros),initial=0)>1e-5:raise ValueError("Nonzero fixed "+mode)
                vals=vals[:,b["active"]]
            v[mode]=vals
        for name in ("z1","z2","tind","thov","lmtz","thz1","s1","s1p","s2","s2p","enode","wpay","wdpay","vload"):
            axes=range(1,n+1) if ix[name].shape[1]==n else range(V)
            v[name]=np.asarray([[d[f"{name}[{k},{j}]"] for j in axes] for k in range(K)],float)
    else:raise ValueError("Missing complete parcel plan")
    return consign_derive(b,v)


def _check_reported_objective(candidate, report, tolerance=1e-5):
    """Compare optional score claims only after the complete decision audit."""
    import math
    from numbers import Real

    if "objective_recomputed" not in report:
        return report
    actual = report["objective_recomputed"]
    if not math.isfinite(actual):
        return dict(passed=False, error="Nonfinite objective from decision replay")
    report["feasibility_passed"] = bool(report["passed"])
    report["objective_checked"] = True
    # A flat numeric template may be wrapped as decision_values by the adapter.
    for source in (candidate, candidate.get("decision_values")):
        if not isinstance(source, dict):
            continue
        for key in ("objective_value", "objective"):
            if key not in source:
                continue
            value = source[key]
            try:
                valid = isinstance(value, Real) and not isinstance(value, bool) and math.isfinite(value)
                error = abs(actual - value) if valid else None
            except (OverflowError, TypeError):
                error = None
            if error is None or not math.isfinite(error) or error > tolerance:
                report.update(passed=False, reported_objective_verified=False,
                              reason=f"Reported {key} differs from the recomputed objective"
                              if error is not None else f"Invalid reported {key}")
                if error is not None and math.isfinite(error):
                    report["objective_error"] = float(error)
                return report
            report["reported_objective_verified"] = True
            report["objective_error"] = max(report.get("objective_error", 0), float(error))
    return report


def consign_check(data,sol):
    return _check_reported_objective(sol, _audit_consign_check(data,sol))


def _audit_consign_check(data,sol):
    import math
    try:
        b=consign_axes(data);v=consign_unpack(b,sol);report=consign_verify(b,v)
        report["nonconstant_variables"]=consign_nonfixed(b)
        return report
    except (ValueError,TypeError,KeyError,IndexError,OverflowError) as exc:
        return dict(passed=False,error=str(exc),method="commercial_ground_consignments_source_equations")


def consign_solve(data,limit=3600.,template_start=None):
    import gurobipy as gp,numpy as np,time,os
    begin=time.monotonic();limit=min(float(limit),3600.);deadline=min(begin+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    b=consign_axes(data);ix,nv=consign_layout(b);routes=consign_ground_plan(b);start=consign_point(b,routes)
    valid=consign_verify(b,start)
    if not valid["passed"]:raise ValueError(("ground reference",valid))
    lifted=consign_template_start(b,data["ground_consignments"]["template_customers"],template_start) if template_start is not None else None
    lower=consign_lower(b,routes);A,rhs,sense=consign_matrix(b,ix,nv);c,lb,ub,typ=consign_ranges(b,ix,nv,lower)
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"])
        if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=typ,sense=sense,rhs=rhs,constr_csc=(A.data,A.indices,A.indptr)) as m:
            del A,c,rhs,sense,lb,ub,typ
            init=np.empty(nv)
            for name,ids in ix.items():init[ids]=start[name]
            if lifted is not None:m.NumStart=2;m.update();m.Params.StartNumber=0
            m.setAttr("Start",init)
            if lifted is not None:
                m.Params.StartNumber=1;init.fill(gp.GRB.UNDEFINED)
                for name,values in lifted.items():init[ix[name]]=values
                m.setAttr("Start",init)
            del init
            m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9;m.Params.MIPGap=1e-8;m.Params.Presolve=0
            m.Params.TimeLimit=max(0,deadline-time.monotonic()-min(45.,max(4.,limit*.08)));m.optimize()
            if not m.SolCount:raise ValueError(("No native commercial incumbent",m.Status))
            result=np.asarray(m.getAttr("X"));vals={name:result[ids] for name,ids in ix.items()}
            plan=consign_pack(b,vals);obj=float(m.ObjVal)
            if not consign_check(data,dict(parcel_plan=plan,objective_value=obj))["passed"]:
                plan=consign_pack(b,start);obj=valid["objective_recomputed"]
            bound=max(lower,m.ObjBound);gap=max(0.,obj-bound)/max(1,abs(obj))
            meta=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs,nonzeros=m.NumNZs),
                      runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,native_incumbents=m.SolCount,raw_incumbent=m.ObjVal,
                      total_solve_limit_seconds=limit,source_template_routing_start=lifted is not None)
            sol=dict(status="optimal" if m.Status==2 and abs(obj-bound)<=1e-5 else "feasible_not_proven_optimal",objective_value=obj,best_bound=bound,
                     mip_gap=gap,parcel_plan=plan,solver_metadata=meta,
                     optimality_certificate=dict(compulsory_ground_routing_lower_bound=lower,method="Coordinate spans, a subset traveling-salesperson tour and a Held-Karp 1-tree bound over every mandatory ground address price compulsory truck service. All vehicle pairs share the full native delivery and cost equations."),
                     nonconstant_ground_arcs=consign_nonfixed(b),
                     source_reference=dict(ground_routes=routes,objective_value=valid["objective_recomputed"],
                                           validation_against_final_model=valid))
    sol["validation"]=consign_check(data,sol)
    if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
    return sol

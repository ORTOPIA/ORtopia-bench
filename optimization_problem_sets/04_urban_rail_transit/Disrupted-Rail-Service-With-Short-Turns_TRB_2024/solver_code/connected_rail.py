"""One continuous disruption, the original 16 stations, 47 vehicles and persistent OD queues.

A long-horizon coupled extension of the fixed 171/180-service benchmark.
Numba optionally compiles the scalar queue recurrence without changing it.
"""
import base64
import bisect
import heapq
import math
import time
import zlib
from functools import lru_cache
import numpy as np

RAIL_LAYOUT="one-outage-fleet-and-od-v1"
RAIL_POLICIES=((200,200),(250,200),(200,250),(250,250),(300,200),(200,300),
               (300,250),(250,300),(300,300),(350,300),(350,350),(400,350))


def rail_instance(raw,days,rng,pairs=240):
    z=dict(raw["completed_model_data"]);d={**raw,"completed_model_data":z}
    source=np.asarray(z.pop("normal_od_per_min"),dtype=float);z.pop("disrupted_od_per_min")
    if source.shape!=(360,2,16,16):raise ValueError("Expected the source six-hour minute demand field")
    mask=np.flatnonzero(source.sum(0));scale=np.zeros(2*16*16)
    if not (2<=pairs<=240 and days>0 and math.isfinite(days)):raise ValueError("Invalid active OD count or outage duration")
    selected=rng.sample(mask.tolist(),min(len(mask),pairs))
    for index in selected:scale[index]=rng.uniform(.65,1.22)
    profile=(source*scale.reshape(2,16,16)).round(6)
    z["seed"]=rng.randrange(10000000)
    stop=z["T0_s"]+int(86400*days)
    duration=stop+10800
    d["model_variant"]="coupled_extension";d["rail_recovery_layout"]=RAIL_LAYOUT
    d["original_model_dimensions"]={"stations":16,"trains":47,"sections":15,"reference_services":[171,180],
          "published_large_original_finite_coordinate_upper_bound":910592,"source_case_duration_seconds":21600}
    d["case_study"]=dict(d["case_study"],duration=f"one continuous {days:g}-day disruption and recovery opportunity")
    d["disruption_scenario"]=dict(d["disruption_scenario"],duration_min=days*1440)
    d["extension_description"]="One prolonged loss of the same track section, with 24-hour service. The original 360 individually scaled and rounded minute-by-OD rates recur in four six-hour bands; the first band retains those original rates. All physical vehicle rotations and OD queues carry through midnight. Later normal reference services provide the recovery test."
    d["rail_submission"]="zlib/base64 bytes: u32 service count, u32 eligible queue coordinate count, i32 table [id,direction,phase(0 partial/1 loop/2 regular),vehicle(0..19 or 20..46),control departure], followed by all eligible preboarding OD queues as little-endian float64, ordered chronologically by (time,id,visit,destination)."
    z["od_per_minute_at_unit_profile"]=profile.mean(0).tolist();z["daily_6hour_multipliers"]=[1.,1.23,1.39,.66]
    z["minute_od_f64z"]=base64.b64encode(zlib.compress(profile.astype("<f8").tobytes(),6)).decode("ascii")
    z["disruption_s"]=stop-z["T0_s"];z["duration_s"]=duration
    ref=[]
    for r,old in enumerate(z["baseline_eta_s"]):
        vals=list(map(int,old));end=duration+int(z["regular_prefix_eta_s"][r])
        # Existing reference services are retained. The extension uses the
        # source 150-second reference interval on the same physical line.
        vals.extend(range(vals[-1]+150,end+1,150));ref.append(vals)
    z["baseline_eta_s"]=ref
    d["case_study"]["original_timetable_services"]=dict(inbound=len(ref[0]),outbound=len(ref[1]))
    z["initial_queues"]=np.zeros((2,16,16)).tolist()
    return d


def rail_paths(z):
    ans=[]
    for r in (0,1):
        paths=([list(range(9,-1,-1)),list(range(10))+list(range(9,-1,-1)),list(range(15,-1,-1))]
               if r==0 else [list(range(10,16)),list(range(15,9,-1))+list(range(10,16)),list(range(16))])
        for phase,path in enumerate(paths):
            n=len(path);off=[0]
            for a,b in zip(path,path[1:]):
                run=z["turn_s"] if a==b else z["running_out_s" if b>a else "running_in_s"][min(a,b)]
                off.append(off[-1]+run+z["dwell_s"])
            prefix=0 if phase==0 else (off[10 if r==0 else 6] if phase==1 else z["regular_prefix_eta_s"][r])
            dirs=[];eligible=np.zeros((n,16),dtype=bool)
            for i,o in enumerate(path):
                travel=1-r if phase==1 and i<(10 if r==0 else 6) else r
                dirs.append(travel)
                for dest in path[i+1:]:
                    if (dest<o if travel==0 else dest>o) and (phase!=1 or (dest<=9 if r==0 else dest>=10)):
                        eligible[i,dest]=True
            ans.append((np.array(path),np.array(off)-prefix,np.array(dirs),eligible))
    return ans


def rail_plan(d,policy):
    z=d["completed_model_data"];T=z["T0_s"];close=T+z["disruption_s"];paths=rail_paths(z)
    H=d["operational_parameters"]["admissible_headways_s"];turn=z["turn_s"];dwell=z["dwell_s"]
    fleets=[[],[]];last=[T-100]*2;origin=[-1e10]*2;turnlast=[-1e10]*2;jobs=[]
    def add(r,ph,car,eta):
        jid=len(jobs)+1;jobs.append((jid,r,ph,car,eta))
        return eta+paths[3*r+ph][1][-1]+z["depot_shunt_s"][r]
    for r in (0,1):
        kp=z["initial_disrupted_counts"][r];size=z["fleet_by_side"][r];vbase=0 if r==0 else z["fleet_by_side"][0]
        for car in range(kp,size):heapq.heappush(fleets[r],(T-z["depot_initial_stagger_s"][r][car-kp],str(car),vbase+car))
        bars=z["initial_earliest_turn_s"][r]
        for j,bar in enumerate(bars):
            low=max(bar+turn+dwell,last[r]+100)
            if j:low=max(low,bars[j-1]+2*turn+dwell,turnlast[r]+turn+dwell)
            high=bars[-1]+500+turn+dwell-(kp-j)*100
            opt=[last[r]+h for h in H if low<=last[r]+h<=high]
            if not opt:return None
            eta=min(opt);ready=add(r,0,vbase+j,eta);heapq.heappush(fleets[r],(ready,str(j),vbase+j))
            last[r]=eta;turnlast[r]=eta-dwell
        origin[r]=bars[-1]-z["prefix_to_turn_s"][r]
    def vehicle_key(car):
        return ("0-"+str(car)) if car<z["fleet_by_side"][0] else ("1-"+str(car-z["fleet_by_side"][0]))
    # Native heap tie breaking uses the complete source string "r-v".
    fleets=[[(t,vehicle_key(v),v) for t,_,v in f] for f in fleets]
    for f in fleets:heapq.heapify(f)
    for r in (0,1):
        pref=z["prefix_to_turn_s"][r]+turn+dwell;first=True
        while True:
            avail,name,car=fleets[r][0];low=max(last[r]+turn,avail+pref,origin[r]+100+pref)
            opt=[h for h in H if last[r]+h>=low]
            if not opt:return None
            eta=last[r]+min(opt,key=lambda h:(abs(h-policy[r]),h))
            if eta-turn-dwell>=close:break
            if first and eta-turn-dwell>z["initial_earliest_turn_s"][r][-1]+500:return None
            first=False;heapq.heappop(fleets[r])
            ready=add(r,1,car,eta);heapq.heappush(fleets[r],(ready,name,car));last[r]=eta;origin[r]=eta-pref
    ref=z["baseline_eta_s"];agenda=[]
    for r in (0,1):
        idx=bisect.bisect_left(ref[r],max(close+turn+dwell,last[r]+100))
        if idx==len(ref[r]) or ref[r][idx]-last[r]>500:return None
        eta=ref[r][idx];heapq.heappush(agenda,(eta-z["regular_prefix_eta_s"][r],r,eta))
    while agenda:
        origin,r,eta=heapq.heappop(agenda);side=1-r
        ready,name,car=fleets[side][0];pref=z["regular_prefix_eta_s"][r]
        if origin<ready:
            j=bisect.bisect_left(ref[r],max(ready+pref,last[r]+100))
            if j==len(ref[r]):continue
            eta=ref[r][j];origin=eta-pref
        if eta-last[r]>500:return None
        heapq.heappop(fleets[side]);ready=add(r,2,car,eta);heapq.heappush(fleets[r],(ready,name,car))
        last[r]=eta;j=bisect.bisect_left(ref[r],eta+100)
        if j<len(ref[r]) and ref[r][j]-pref<=z["duration_s"]:
            eta=ref[r][j];heapq.heappush(agenda,(eta-pref,r,eta))
    return np.asarray(jobs,dtype=np.int32)


def rail_baseline(d):
    z=d["completed_model_data"];rows=[]
    for r,etas in enumerate(z["baseline_eta_s"]):
        initial=len(rows)+10001
        rows.extend((initial+k,r,2,0,eta) for k,eta in enumerate(etas))
    return np.asarray(rows,dtype=np.int32)


def rail_events(d,jobs,start,cutoff=None):
    paths=rail_paths(d["completed_model_data"]);times=[];js=[];visits=[];types=[]
    for ty,(p,off,directions,mask) in enumerate(paths):
        ids=np.flatnonzero(jobs[:,1]*3+jobs[:,2]==ty);n=len(p)
        times.append((jobs[ids,4,None]+off[None,:]).ravel())
        js.append(np.repeat(ids,n));visits.append(np.tile(np.arange(n),len(ids)))
        types.append(np.full(len(ids)*n,ty,dtype=np.int8))
    t=np.concatenate(times);j=np.concatenate(js).astype(np.int32);v=np.concatenate(visits).astype(np.int8);ty=np.concatenate(types)
    use=(t>=start) if cutoff is None else ((t>=start)&(t<=cutoff))
    t,j,v,ty=t[use],j[use],v[use],ty[use]
    ix=np.lexsort((v,jobs[j,0],t));return t[ix],j[ix],v[ix],ty[ix]


@lru_cache(maxsize=4)
def rail_profile(encoded):
    raw=zlib.decompress(base64.b64decode(encoded,validate=True))
    rates=np.frombuffer(raw,dtype="<f8").reshape((360,2,16,16))
    if not np.isfinite(rates).all() or rates.min()<0:raise ValueError("Invalid original demand profile")
    zero=np.zeros((1,2,16,16))
    cf=np.concatenate((zero,rates.cumsum(0)))
    cg=np.concatenate((zero,(rates*(60*np.arange(360)+30)[:,None,None,None]).cumsum(0)))
    return rates,cf,cg


def rail_clock(times,mults):
    x=np.atleast_1d(np.asarray(times,dtype=float));days=np.floor(x/86400);local=x-days*86400
    band=(local//21600).astype(int);within=local-21600*band
    minute=(within//60).astype(int);fraction=(within-60*minute)/60
    mult=np.array(mults);prefix=np.r_[0,mult.cumsum()];weighted=np.r_[0,(np.arange(4)*mult).cumsum()]
    weight=days*prefix[-1]+prefix[band]
    preceding_origin=86400*prefix[-1]*days*(days-1)/2+21600*days*weighted[-1]+86400*days*prefix[band]+21600*weighted[band]
    return np.column_stack((weight,preceding_origin,mult[band],86400*days+21600*band,minute,fraction,minute*60+30*fraction))


def rail_at(z,t):
    rates,cf,cg=rail_profile(z["minute_od_f64z"])
    wc,mc,f,origin,m,frac,center=rail_clock(t,z["daily_6hour_multipliers"])[0];m=int(m)
    partial=cf[m]+rates[m]*frac
    return np.stack((wc*cf[-1]+f*partial,mc*cf[-1]+wc*cg[-1]+f*(origin*partial+cg[m]+rates[m]*frac*center)))


def rail_kernel(t,js,vis,ty,path,directions,eligible,dt,energy_c,operating,rates,cf,cg,
                boundary,clocks,blocked_start,blocked_end,closing,normal,queue,cap,start,tare,body,num_jobs,snapshot,capture):
    on=np.zeros((num_jobs,16));left=np.full((num_jobs,16),-1.)
    previous=boundary[0].copy();prev_t=np.full((2,16),start,dtype=np.float64)
    counted=0;samples=np.zeros(capture,dtype=np.float64);required=0;peak=0.;wait=0.;eng=0.;op=0.;max_error=0.
    for z in range(len(t)):
        i=js[z];k=vis[z];h=ty[z];o=path[h,k];r=directions[h,k];now=t[z]
        wc,mc,f,origin,m_float,frac,center=clocks[z];m=int(m_float)
        tot=0.;carried=0.;on[i,o]=0.
        for b in range(16):
            same=(o<10)==(b<10)
            if not normal and not same and now<closing:
                cum=blocked_start[0,r,o,b];moment=blocked_start[1,r,o,b]
            else:
                partial=cf[m,r,o,b]+rates[m,r,o,b]*frac
                cum=wc*cf[360,r,o,b]+f*partial
                moment=mc*cf[360,r,o,b]+wc*cg[360,r,o,b]+f*(origin*partial+cg[m,r,o,b]+rates[m,r,o,b]*frac*center)
                if not normal and not same:
                    cum-=blocked_end[0,r,o,b]-blocked_start[0,r,o,b]
                    moment-=blocked_end[1,r,o,b]-blocked_start[1,r,o,b]
            delta=cum-previous[0,r,o,b]
            wait+=(now-prev_t[r,o])*queue[r,o,b]+now*delta-(moment-previous[1,r,o,b])
            queue[r,o,b]+=delta;previous[0,r,o,b]=cum;previous[1,r,o,b]=moment
            if eligible[h,k,b]:
                tot+=queue[r,o,b]
                if cf[360,r,o,b]>0:
                    if capture>0 and counted<len(samples):samples[counted]=queue[r,o,b]
                    if queue[r,o,b]>0:required+=1
                    counted+=1
            carried+=on[i,b]
        prev_t[r,o]=now
        share=max(0.,min(1.,(cap-carried)/tot)) if tot>0 else 0.
        remain=0.;occup=0.
        for b in range(16):
            flow=queue[r,o,b]*share if eligible[h,k,b] else 0.
            queue[r,o,b]-=flow;on[i,b]+=flow;remain+=queue[r,o,b];occup+=on[i,b]
            max_error=max(max_error,-queue[r,o,b],-on[i,b])
        peak=max(peak,occup);max_error=max(max_error,occup-cap);left[i,o]=remain
        if dt[h,k]>0:
            eng+=energy_c[h,k]*(tare+body*occup);op+=operating[h,k]
    if snapshot:
        for r in range(2):
            for o in range(16):
                for b in range(16):
                    queue[r,o,b]+=boundary[1,0,r,o,b]-previous[0,r,o,b]
    return wait,eng,op,peak,max_error,float(on.sum()),left,counted,required,samples

_RAIL_COMPILED=None


def rail_eval(d,jobs,normal=False,cutoff=None,capture=False):
    global _RAIL_COMPILED
    if _RAIL_COMPILED is None:
        try:
            from numba import njit
            _RAIL_COMPILED=njit(rail_kernel)
        except ImportError:_RAIL_COMPILED=rail_kernel
    z=d["completed_model_data"];start=0 if normal else z["T0_s"]
    t,j,v,ty=rail_events(d,jobs,start,cutoff)
    pth=np.zeros((6,20),dtype=np.int64);dirs=np.zeros((6,20),dtype=np.int64);eligible=np.zeros((6,20,16),dtype=bool)
    dt=np.zeros((6,20));cost=np.zeros((6,20));op=np.zeros((6,20))
    cp=d["operational_parameters"]["cost_parameters"];mass=d["operational_parameters"]["mass_parameters"]
    for h,(path,off,direction,mask) in enumerate(rail_paths(z)):
        n=len(path);pth[h,:n]=path;dirs[h,:n]=direction;eligible[h,:n]=mask
        for i,(a,b) in enumerate(zip(path,path[1:])):
            if a==b:continue
            edge=min(a,b);dt[h,i]=off[i+1]-off[i];cost[h,i]=cp["energy_price_gbp_per_kwh"]*z["energy_kwh_per_ton"][edge]
            op[h,i]=cp["distance_based_operating_cost_gbp_per_m"]*z["distance_m"][edge]+cp["time_based_operating_cost_gbp_per_s"]*dt[h,i]
    m=z["daily_6hour_multipliers"]
    rates,cf,cg=rail_profile(z["minute_od_f64z"])
    clocks=rail_clock(t,m);closing=z["T0_s"]+z["disruption_s"]
    bstart=rail_at(z,z["T0_s"]);bend=rail_at(z,closing)
    boundary=np.stack((rail_at(z,start),rail_at(z,cutoff or start)))
    q=np.zeros((2,16,16)) if normal else np.array(z["initial_queues"],dtype=float)
    cardinality=int(eligible[ty,v].sum()) if capture else 0
    res=_RAIL_COMPILED(t,j,v,ty,pth,dirs,eligible,dt,cost,op,rates,cf,cg,boundary,clocks,bstart,bend,closing,normal,q,d["case_study"]["train_capacity_passengers"],
           float(start),mass["train_tare_mass_metric_tons"],mass["passenger_with_belongings_metric_tons"],len(jobs),cutoff is not None,cardinality)
    wait,energy,movement,peak,err,aboard,left,count,positive,samples=res
    total=wait*cp["passenger_waiting_time_gbp_per_h"]/3600+energy+movement+cp["short_turning_cost_gbp_per_train"]*(jobs[:,2]!=2).sum()
    return dict(cost=float(total),waiting=float(wait),energy=float(energy),movement=float(movement),peak=float(peak),err=float(err),
                aboard=float(aboard),left=left,count=int(count),positive=int(positive),samples=samples[:count],events=len(t),queue=q)

def rail_schedule_check(d,jobs):
    z=d["completed_model_data"];T=z["T0_s"];end=T+z["disruption_s"];hset=set(d["operational_parameters"]["admissible_headways_s"])
    def req(ok,reason):
        if not ok:raise ArithmeticError(reason)
    req(jobs.shape[1]==5 and len(jobs)>0 and len(np.unique(jobs[:,0]))==len(jobs),"duplicate or missing service identifiers")
    req(np.all((jobs[:,1]>=0)&(jobs[:,1]<2)&(jobs[:,2]>=0)&(jobs[:,2]<=2)&(jobs[:,3]>=0)&(jobs[:,3]<47)),"original direction, phase or physical train domain")
    paths=rail_paths(z);fleet=[[],[]];later=[];ends={}
    def key(car):
        return f"0-{car}" if car<z["fleet_by_side"][0] else f"1-{car-z['fleet_by_side'][0]}"
    for r in (0,1):
        seq=sorted(jobs[jobs[:,1]==r].tolist(),key=lambda q:q[4]);last=T-100;turnend=-1e20
        bars=z["initial_earliest_turn_s"][r];kp=len(bars);base=0 if r==0 else z["fleet_by_side"][0]
        for car in range(kp,z["fleet_by_side"][r]):
            heapq.heappush(fleet[r],(T-z["depot_initial_stagger_s"][r][car-kp],key(base+car),base+car))
        req(len(seq)>kp and seq[-1][2]==2,"missing regular recovery endpoint")
        ref=set(z["baseline_eta_s"][r])
        for index,(jid,_,phase,car,eta) in enumerate(seq):
            path,off,_,_=paths[3*r+phase];origin=eta+off[0];arrival=eta+off[-1]
            req(eta-last in hset,"headway recursion and discrete decisions")
            req(origin>=T and np.all(np.diff(off)>0),"finite post-disruption route geometry")
            if index<kp:
                req(car==base+index and phase==0,"assigned initially disrupted physical train")
                low=bars[index]+z["turn_s"]+z["dwell_s"]
                if index:low=max(low,bars[index-1]+2*z["turn_s"]+z["dwell_s"])
                req(low<=eta<=bars[-1]+500+z["turn_s"]+z["dwell_s"]-(kp-index)*100,"initial turning availability")
                heapq.heappush(fleet[r],(arrival+z["depot_shunt_s"][r],key(car),car))
            else:
                req(phase==(1 if eta-z["turn_s"]-z["dwell_s"]<end else 2),"phase selection at actual blockage clearance")
                if phase==1:req(eta-last>=z["turn_s"],"minimum short-turn headway")
                else:
                    req(eta in ref,"regular reference timetable departure")
                    crossing=next(i for i,(a,b) in enumerate(zip(path,path[1:])) if {a,b}=={9,10})
                    req(eta+off[crossing]>=end,"blocked section crossed before clearance")
                later.append((origin,r,eta,int(path[0]!=0),int(path[-1]!=0),arrival,car))
            if phase!=2:
                req(eta-z["dwell_s"]-z["turn_s"]>=turnend,"physical turn facility overlap")
                turnend=eta-z["dwell_s"]
            last=eta
        ends[r]=seq[-1][4]
    for origin,r,eta,side,finish,arrival,car in sorted(later):
        req(bool(fleet[side]),"no physical train available at origin")
        ready,_,expected=heapq.heappop(fleet[side]);req(car==expected and origin>=ready,"physical train continuity, FIFO or shunt")
        heapq.heappush(fleet[finish],(arrival+z["depot_shunt_s"][finish],key(car),car))
    t,j,v,h=rail_events(d,jobs,T)
    group=np.zeros(len(t),dtype=np.int32)
    for a,(path,off,dirs,mask) in enumerate(paths):
        at=h==a;group[at]=dirs[v[at]]*16+path[v[at]]
    order=np.lexsort((t,group));tt=t[order];gg=group[order]
    req(np.all((gg[1:]!=gg[:-1]) | (np.diff(tt)>=100)),"station safety headway")
    return ends


def rail_reference(d):
    z=d["completed_model_data"];base=rail_baseline(d)
    # Baseline trains have the same complete normal trajectory before and after
    # the disruption. Only runs that could reach T0 are needed for initialization.
    early=base[base[:,4]<=z["T0_s"]+max(z["regular_prefix_eta_s"])]
    q=rail_eval(d,early,normal=True,cutoff=z["T0_s"])["queue"]
    computed=rail_eval(d,base,normal=True)
    return q,{(int(r),int(eta)):computed["left"][i] for i,(_,r,_,_,eta) in enumerate(base)}


def rail_cut(d,jobs,ref):
    trial=rail_eval(d,jobs);cut={}
    for r in (0,1):
        for i in np.flatnonzero((jobs[:,1]==r)&(jobs[:,2]==2)):
            eta=jobs[i,4]
            if np.all(trial["left"][i]<=ref[r,eta]+1e-7):
                cut[r]=eta;break
    if len(cut)!=2:return None
    kept=jobs[jobs[:,4]<=np.where(jobs[:,1]==0,cut[0],cut[1])]
    result=rail_eval(d,kept)
    for r in (0,1):
        end=np.flatnonzero((kept[:,1]==r)&(kept[:,4]==cut[r]))[0]
        if np.any(result["left"][end]>ref[r,cut[r]]+1e-7):return None
    return kept,result


def rail_pack(jobs,values):
    compressor=zlib.compressobj(6);parts=[]
    for piece in (np.array([len(jobs),len(values)],dtype="<u4"),np.asarray(jobs,dtype="<i4"),np.asarray(values,dtype="<f8")):
        parts.append(compressor.compress(np.ascontiguousarray(piece).data))
    return base64.b64encode(b"".join([*parts,compressor.flush()])).decode("ascii")


def rail_unpack(d,value):
    z=d["completed_model_data"];maximum=sum((r[-1]-z["T0_s"]+100)//100+1 for r in z["baseline_eta_s"])
    maximum_bytes=8+int(maximum)*(20+8*20*15)
    if not isinstance(value,str) or len(value)>2*maximum_bytes+1024:raise ValueError("Invalid rail schedule encoding")
    try:
        raw=base64.b64decode(value,validate=True);dec=zlib.decompressobj()
        head=dec.decompress(raw,8)
    except (ValueError,zlib.error) as exc:raise ValueError("Invalid rail schedule encoding") from exc
    if len(head)!=8:raise ValueError("Incomplete sizes for train and OD coordinates")
    jobs,n=(int(x) for x in np.frombuffer(head,dtype="<u4"))
    if not 0<jobs<=maximum or not 0<n<=jobs*20*15:raise ValueError("Rail coordinates exceed the finite event topology")
    remaining=20*jobs+8*n
    try:buf=dec.decompress(dec.unconsumed_tail,remaining+1)
    except zlib.error as exc:raise ValueError("Invalid rail schedule encoding") from exc
    if len(buf)!=remaining or not dec.eof or dec.unused_data or dec.unconsumed_tail:raise ValueError("Incomplete rail decision coordinates or trailing data")
    table=np.frombuffer(buf,dtype="<i4",count=jobs*5).reshape(jobs,5)
    q=np.frombuffer(buf,dtype="<f8",count=n,offset=20*jobs)
    if not np.isfinite(q).all():raise ValueError("Nonfinite OD queue state")
    return table,q


def rail_checked(d,jobs,submitted,obj,base=None):
    try:
        ends=rail_schedule_check(d,jobs)
        initial,ref=rail_reference(d) if base is None else base
        if np.max(abs(initial-np.array(d["completed_model_data"]["initial_queues"])))>1e-6:
            raise ArithmeticError("initial state differs from the normal timetable")
        result=rail_eval(d,jobs,capture=True)
        if len(submitted)!=result["count"]:raise ValueError("Incomplete reachable OD state axis")
        err=np.max(abs(submitted-result["samples"]))
        if err>1e-6:raise ArithmeticError("original OD queue balance violated")
        for r,eta in ends.items():
            i=np.flatnonzero((jobs[:,1]==r)&(jobs[:,4]==eta))[0]
            if np.any(result["left"][i]>ref[r,eta]+1e-6):raise ArithmeticError("regular recovery platform dominance")
        if result["err"]>1e-6 or result["aboard"]>1e-5:raise ArithmeticError("train capacity, delivered passengers or OD nonnegativity")
        if not math.isfinite(obj) or abs(obj+result["cost"])>1e-4:raise ArithmeticError("reported rail objective is inconsistent")
        return dict(passed=True,model_variant="coupled_extension",variables=result["positive"],constraints=result["positive"],
                    variables_are_lower_bound=True,constraints_are_lower_bound=True,finite_gurobi_model=False,
                    individual_headway_decisions=len(jobs),assigned_vehicle_services=len(jobs),actual_station_visits=result["events"],
                    submitted_distinct_preboarding_od_states=result["count"],positive_preboarding_od_states=result["positive"],
                    max_state_error=float(err),max_load=result["peak"],objective_recomputed=-result["cost"],
                    method="original FIFO vehicles, legal phases, station safety, OD queue/boarding/load recurrence, full cost and both normal-service recovery endpoints",
                    count_semantics="Only positive reachable preboarding destination queues in separate actual station service occurrences are counted, once each, with one original queue balance per coordinate. Controls are listed separately; baseline, exogenous arrivals, repeated log fields and tested policies excluded.")
    except ArithmeticError as exc:return dict(passed=False,violations=[str(exc)])


def rail_check(d,candidate):
    if d.get("rail_headway_calendar")=="single-long-renewal-headways-v1":return calendar_check(d,candidate)
    try:
        jobs,q=rail_unpack(d,candidate["rail_primal"])
        return rail_checked(d,jobs,q,candidate["objective"])
    except (ValueError,KeyError,TypeError,zlib.error) as exc:return dict(passed=False,error=str(exc))


def rail_generate(d,time_limit=3600):
    start=time.monotonic()
    z=d["completed_model_data"];cap=d["case_study"]
    cap["train_capacity_passengers"]=100000
    initial,unused=rail_reference(d);z["initial_queues"]=initial.tolist()
    for headway in ((200,200),(250,250),(300,300),(350,300)):
        witness=rail_plan(d,headway)
        if witness is None:continue
        peak=rail_eval(d,witness)["peak"]
        cap["train_capacity_passengers"]=max(1,math.ceil(peak*.985))
        initial,refs=rail_reference(d);z["initial_queues"]=initial.tolist()
        rec=rail_cut(d,witness,refs)
        if rec is not None:break
        cap["train_capacity_passengers"]=100000;z["initial_queues"]=rail_reference(d)[0].tolist()
    else:raise ValueError("No original train capacity calibration produced recovered service")
    result=rail_optimize(d,initial,refs,start,time_limit)
    result["inverse_capacity_calibration"]=dict(headways=headway,uncapped_peak=peak,train_capacity=cap["train_capacity_passengers"])
    return result


def rail_solve(d,time_limit=3600):
    if d.get("rail_headway_calendar")=="single-long-renewal-headways-v1":return calendar_solve(d,time_limit)
    start=time.monotonic();initial,refs=rail_reference(d)
    if np.max(abs(initial-np.asarray(d["completed_model_data"]["initial_queues"])))>1e-6:
        raise ValueError("Frozen initial queues differ from the reference timetable")
    return rail_optimize(d,initial,refs,start,time_limit)


def rail_optimize(d,initial,refs,start,time_limit):
    best=None;tested=[]
    for policy in RAIL_POLICIES:
        if time.monotonic()-start>=time_limit-30:break
        jobs=rail_plan(d,policy)
        rec=rail_cut(d,jobs,refs) if jobs is not None else None
        tested.append(dict(headways=policy,constructed=jobs is not None,recovered=rec is not None,objective=-rec[1]["cost"] if rec else None))
        if rec and (best is None or rec[1]["cost"]<best[1]["cost"]):best=rec
    if best is None:raise ValueError("No recovered incumbent")
    jobs,summary=best;full=rail_eval(d,jobs,capture=True);obj=-full["cost"]
    check=rail_checked(d,jobs,full["samples"],obj,(initial,refs))
    if not check["passed"]:raise ValueError(check)
    return dict(status="feasible_not_proven_optimal",model_variant="coupled_extension",rail_primal=rail_pack(jobs,full["samples"]),
        objective=obj,validation=check,tested_policies=tested,objective_bound=None,proven_optimal=False,
        configured_time_limit_seconds=time_limit,solver_metadata=dict(method="source twelve-headway policy search",elapsed_seconds=time.monotonic()-start))

"""Evaluate the source FIFO timetable and OD recurrence on one prolonged closure."""

RAIL_HEADWAY_CALENDAR='single-long-renewal-headways-v1'

def calendar_data(raw,days,rng):
    data=rail_instance(raw,days,rng,240);z=data['completed_model_data'];rates=rail_profile(z['minute_od_f64z'])[0]
    # Two local journeys and two journeys over the closed edge. These four
    # true markets have disjoint ridden track edges in the same direction.
    markets=[(0,8,7),(0,10,9),(1,12,13),(1,9,10)]
    thin=np.zeros_like(rates)
    for r,o,b in markets:
        if float(rates[:,r,o,b].sum())<=0:raise ValueError('Input has no demand for a retained real OD')
        thin[:,r,o,b]=rates[:,r,o,b]
    z['minute_od_f64z']=base64.b64encode(zlib.compress(thin.astype('<f8').tobytes(),6)).decode('ascii')
    z['od_per_minute_at_unit_profile']=thin.mean(0).tolist()
    z['active_passenger_markets']=[list(row) for row in markets];data['rail_headway_calendar']=RAIL_HEADWAY_CALENDAR
    data['extension_description']='One prolonged track renewal separates the same two parts of the original 16-station line. All 47 trainsets, depot availability and turning capacity carry through every calendar day to the final reopening. Two local and two cross-closure passenger markets use the original minute rates. Both sides must rejoin the common normal timetable and satisfy the original queue recovery test.'
    data['rail_submission']='Base64(zlib(little-endian int32 service table)). Each row contains the source service id, direction, phase, actual FIFO trainset and its dispatch epoch. Consecutive epochs imply the full original controllable headway vector. The checker recomputes all passenger states and costs.'
    return data

def calendar_baseline(d):
    tables=[]
    for r,val in enumerate(d['completed_model_data']['baseline_eta_s']):
        v=np.asarray(val,dtype=np.int32);q=np.zeros((len(v),5),dtype=np.int32)
        q[:,0]=np.arange(len(v),dtype=np.int32)+(10001 if r==0 else 10001+len(tables[0]))
        q[:,1]=r;q[:,2]=2;q[:,4]=v;tables.append(q)
    return np.concatenate(tables)

def calendar_axis(data,jobs):
    return [np.flatnonzero(jobs[:,1]*3+jobs[:,2]==h) for h in range(6)]

def calendar_groups(paths,axes,jobs,station,direction):
    rows=[]
    for kind,(path,offset,dirs,eligible) in enumerate(paths):
        for visit in np.flatnonzero((path==station)&(dirs==direction)):
            if len(axes[kind]):rows.append((kind,int(visit),jobs[axes[kind],4]+int(offset[visit]),axes[kind]))
    return rows

def calendar_check_schedule(d,jobs):
    z=d['completed_model_data'];paths=rail_paths(z);axes=calendar_axis(d,jobs)
    start=z['T0_s'];end=start+z['disruption_s'];times=jobs[:,4];fleets=[[],[]];evt=[];ends={}
    def require(good,name):
        if not good:raise ArithmeticError(name)
    require(jobs.ndim==2 and jobs.shape[1]==5 and len(jobs)>0 and len(np.unique(jobs[:,0]))==len(jobs),'Duplicate or missing service identifiers')
    require(np.all((jobs[:,1]>=0)&(jobs[:,1]<=1)&(jobs[:,2]>=0)&(jobs[:,2]<=2)&(jobs[:,3]>=0)&(jobs[:,3]<47)),'Invalid route or rolling stock')
    def tag(car):
        return f"0-{car}" if car<z['fleet_by_side'][0] else f"1-{car-z['fleet_by_side'][0]}"
    for r in range(2):
        bars=z['initial_earliest_turn_s'][r];kp=len(bars);base=0 if r==0 else z['fleet_by_side'][0]
        seq=np.flatnonzero(jobs[:,1]==r);seq=seq[np.argsort(times[seq],kind='stable')];h=jobs[seq,2];t=times[seq]
        require(len(seq)>kp and h[-1]==2 and np.all(h[:kp]==0) and np.all(h[kp:]>0),'Missing disruption phase or recovered endpoint')
        diff=np.diff(t,prepend=start-100);require(np.all(np.isin(diff,d['operational_parameters']['admissible_headways_s'])),'Discrete service headway')
        require(np.all((h[kp:]==1)==(t[kp:]-z['turn_s']-z['dwell_s']<end)),'Clearance phase')
        require(np.all(diff[h==1]>=z['turn_s']) and np.all(np.diff(t[h!=2])>=z['turn_s']),'Physical turning facility overlap')
        normal=t[h==2];ref=np.asarray(z['baseline_eta_s'][r]);indices=np.searchsorted(ref,normal)
        require(np.all(indices<len(ref)) and np.array_equal(ref[indices],normal),'Return to the normal departure grid')
        for car in range(kp,z['fleet_by_side'][r]):heapq.heappush(fleets[r],(start-z['depot_initial_stagger_s'][r][car-kp],tag(base+car),base+car))
        for j,idx in enumerate(seq[:kp]):
            car=int(jobs[idx,3]);eta=int(times[idx]);turn=z['turn_s'];dw=z['dwell_s'];earliest=bars[j]+turn+dw
            if j:earliest=max(earliest,bars[j-1]+2*turn+dw)
            require(car==base+j and earliest<=eta<=bars[-1]+500+turn+dw-(kp-j)*100,'Initially disrupted train availability')
            heapq.heappush(fleets[r],(eta+int(paths[3*r][1][-1])+z['depot_shunt_s'][r],tag(car),car))
        ends[r]=int(t[-1])
    for kind,(path,off,dirs,eligible) in enumerate(paths):
        ix=axes[kind];r,ph=divmod(kind,3)
        require(np.all(times[ix]+off[0]>=start) and np.all(np.diff(off)>0),'Clock or path geometry')
        if ph==2:
            crossing=next(i for i,(a,b) in enumerate(zip(path,path[1:])) if {a,b}=={9,10})
            require(np.all(times[ix]+off[crossing]>=end),'Blocked crossing')
        if ph and len(ix):evt.append(np.column_stack((times[ix]+off[0],np.full(len(ix),r),times[ix],np.full(len(ix),int(path[0]!=0)),np.full(len(ix),int(path[-1]!=0)),times[ix]+off[-1],jobs[ix,3])).astype(np.int32))
    all_events=np.concatenate(evt);order=np.lexsort((all_events[:,2],all_events[:,1],all_events[:,0]))
    for ori,direction,eta,side,finish,arrival,car in all_events[order]:
        if not fleets[side]:raise ArithmeticError('Empty rolling-stock depot')
        ready,label,expected=heapq.heappop(fleets[side])
        if ready>ori or expected!=car:raise ArithmeticError('FIFO order or physical train not ready')
        heapq.heappush(fleets[finish],(int(arrival)+z['depot_shunt_s'][finish],label,expected))
    for r in range(2):
        for o in range(16):
            t=np.concatenate([val[2] for val in calendar_groups(paths,axes,jobs,o,r)])
            require(np.all(np.diff(np.sort(t[t>=start]))>=100),'Station safety headway')
    return ends

def calendar_integrals(epoch,rate,cf,cg,mults):
    day=epoch//86400.;local=epoch-day*86400.;band=int(local//21600.);raw=local-21600.*band;minute=int(raw//60.);frac=(raw-60.*minute)/60.
    mass=0.;moment=0.;partial=cf[minute]+rate[minute]*frac;pc=cg[minute]+rate[minute]*frac*(minute*60.+30.*frac)
    for j in range(4):
        m=mults[j];mass+=day*m*cf[360];moment+=m*(day*cg[360]+(86400.*day*(day-1.)/2.+21600.*day*j)*cf[360])
        if j<band:mass+=m*cf[360];moment+=m*(cg[360]+(86400.*day+21600.*j)*cf[360])
    mass+=mults[band]*partial;moment+=mults[band]*(pc+(86400.*day+21600.*band)*partial)
    return mass,moment

def calendar_recurrence(t,allowed,energy,rate,cf,cg,mults,initial,capacity,start,closing,cross,cutoff):
    prev,pm=calendar_integrals(start,rate,cf,cg,mults);bst,bsm=prev,pm
    bend,bem=calendar_integrals(closing,rate,cf,cg,mults)
    q=initial;before=start;wait=0.;passenger_energy=0.;peak=0.;positive=0;left=np.empty(len(t))
    for i,now in enumerate(t):
        cum,mo=calendar_integrals(float(now),rate,cf,cg,mults)
        if cross:
            if now<closing:cum=bst;mo=bsm
            else:cum-=bend-bst;mo-=bem-bsm
        delta=cum-prev;wait+=(now-before)*q+now*delta-(mo-pm);q+=delta
        if allowed[i]:
            if q>0:positive+=1
            served=min(capacity,max(0.,q));q-=served;peak=max(peak,served);passenger_energy+=energy[i]*served
        left[i]=q;prev=cum;pm=mo;before=now
    if cutoff>=0:
        mass,_=calendar_integrals(cutoff,rate,cf,cg,mults);q+=mass-prev
    return wait,passenger_energy,peak,positive,left,q

_CALENDAR_RECURSION=None

def calendar_eval(d,jobs,normal=False,cutoff=None):
    global _CALENDAR_RECURSION,calendar_integrals
    if _CALENDAR_RECURSION is None:
        from numba import njit
        calendar_integrals=njit(calendar_integrals)
        _CALENDAR_RECURSION=njit(calendar_recurrence)
    z=d['completed_model_data'];paths=rail_paths(z);axes=calendar_axis(d,jobs);par=d['operational_parameters'];cp=par['cost_parameters'];mass=par['mass_parameters'];cap=d['case_study']['train_capacity_passengers']
    start=0 if normal else z['T0_s'];closing=z['T0_s']+z['disruption_s'];markets=[tuple(m) for m in z['active_passenger_markets']]
    if markets!=[(0,8,7),(0,10,9),(1,12,13),(1,9,10)]:raise ValueError('Calendar evaluator requires disjoint sectors and the two true crossing markets')
    rates,cf,cg=rail_profile(z['minute_od_f64z'])
    if set(map(tuple,np.argwhere(cf[-1]>0)))!=set(markets):raise ValueError('Unexpected nonzero demand on an unlisted OD')
    q=np.zeros((2,16,16)) if normal else np.asarray(z['initial_queues'],dtype=float).copy()
    if np.count_nonzero(q)>sum(q[r,o,b]!=0 for r,o,b in markets):raise ValueError('Unexpected initial queue')
    e0=0.;op=0.;events=0;variable_energy=0.;wait=0.;peak=0.;positive=0
    per_route=[]
    for kind,(path,off,dirs,eligible) in enumerate(paths):
        prices=np.zeros(len(path));eta=jobs[axes[kind],4]
        for v,a in enumerate(path):
            on=eta+off[v];nn=np.count_nonzero(on>=start) if cutoff is None else np.count_nonzero((on>=start)&(on<=cutoff));events+=nn
            if v+1==len(path) or a==path[v+1]:continue
            edge=min(a,path[v+1]);prices[v]=cp['energy_price_gbp_per_kwh']*z['energy_kwh_per_ton'][edge]
            e0+=nn*prices[v]*mass['train_tare_mass_metric_tons']
            op+=nn*(cp['distance_based_operating_cost_gbp_per_m']*z['distance_m'][edge]+cp['time_based_operating_cost_gbp_per_s']*(off[v+1]-off[v]))
        per_route.append(prices)
    # Only normal service endpoints enter the recovery test. Keeping these
    # four balances avoids allocating a train-by-all-stations history.
    tail=np.flatnonzero((jobs[:,2]==2)&(jobs[:,4]>=closing-500))
    ti=np.full(len(jobs),-1,dtype=np.int32);ti[tail]=np.arange(len(tail));endq=np.zeros((len(tail),4))
    for c,(r,o,b) in enumerate(markets):
        periods=[];ids=[];use=[];prices=[]
        for kind,v,all_times,ax in calendar_groups(paths,axes,jobs,o,r):
            path,off,_,eligible=paths[kind];mask=all_times>=start
            if cutoff is not None:mask&=all_times<=cutoff
            if not mask.any():continue
            tt=all_times[mask];ok=bool(eligible[v,b]);price=0.
            if ok:
                end=v+1+int(np.flatnonzero(path[v+1:]==b)[0]);price=float(sum(per_route[kind][v:end]))*mass['passenger_with_belongings_metric_tons']
            periods.append(tt);ids.append(ax[mask]);use.append(np.full(len(tt),ok));prices.append(np.full(len(tt),price))
        if not periods:
            if cutoff is not None:q[r,o,b]=float(rail_at(z,cutoff)[0,r,o,b]-rail_at(z,start)[0,r,o,b])+q[r,o,b]
            continue
        t=np.concatenate(periods);ix=np.concatenate(ids);order=np.lexsort((jobs[ix,0],t));ix=ix[order]
        result=_CALENDAR_RECURSION(t[order],np.concatenate(use)[order],np.concatenate(prices)[order],rates[:,r,o,b],cf[:,r,o,b],cg[:,r,o,b],np.asarray(z['daily_6hour_multipliers']),q[r,o,b],float(cap),float(start),float(closing),not normal and (o<10)!=(b<10),float(-1 if cutoff is None else cutoff))
        dw,pe,pk,pos,remaining,final=result;wait+=dw;variable_energy+=pe;peak=max(peak,pk);positive+=pos;q[r,o,b]=final
        relevant=ti[ix]>=0;endq[ti[ix[relevant]],c]=remaining[relevant]
    cost=wait*cp['passenger_waiting_time_gbp_per_h']/3600.+e0+variable_energy+op+cp['short_turning_cost_gbp_per_train']*np.count_nonzero(jobs[:,2]!=2)
    return dict(cost=float(cost),waiting=float(wait),energy=float(e0+variable_energy),movement=float(op),peak=float(peak),positive=int(positive),events=int(events),queue=q,endpoint={ (int(jobs[i,1]),int(jobs[i,4])):endq[j] for j,i in enumerate(tail)})

def calendar_reference(d):
    z=d['completed_model_data'];base=calendar_baseline(d)
    early=base[base[:,4]<=z['T0_s']+max(z['regular_prefix_eta_s'])]
    return calendar_eval(d,early,True,z['T0_s'])['queue'],calendar_eval(d,base,True)['endpoint']

def calendar_cut(d,jobs,reference):
    if jobs is None:return None
    s=calendar_eval(d,jobs);ends={}
    for (r,eta),left in sorted(s['endpoint'].items()):
        if r not in ends and np.all(left<=reference[r,eta]+1e-7):ends[r]=eta
    if len(ends)!=2:return None
    keep=jobs[jobs[:,4]<=np.where(jobs[:,1]==0,ends[0],ends[1])]
    s=calendar_eval(d,keep)
    if any(np.any(s['endpoint'][r,eta]>reference[r,eta]+1e-7) for r,eta in ends.items()):return None
    return keep,s

def calendar_alternative(jobs):
    # Move every other middle departure by 50 s. Adjacent dispatches return
    # to the common timeline, so no drift accumulates at the reopening.
    alt=jobs.copy();changed=0
    for r in (0,1):
        idx=np.flatnonzero((alt[:,1]==r)&(alt[:,2]==1));idx=idx[np.argsort(alt[idx,4])]
        idx=idx[120:-120];idx=idx[:(len(idx)//2)*2];alt[idx[::2],4]+=50
        if len(idx):
            q=np.flatnonzero((jobs[:,1]==r)&(jobs[:,2]==1));q=q[np.argsort(jobs[q,4])]
            actual=int(np.count_nonzero(np.diff(alt[q,4])!=np.diff(jobs[q,4])))
            if actual!=len(idx):raise ArithmeticError('Changed timetable intervals disagree with physical headway count')
            changed+=actual
    return alt,changed

def calendar_pack(jobs):
    return base64.b64encode(zlib.compress(np.ascontiguousarray(jobs.astype('<i4')).tobytes(),5)).decode('ascii')

def calendar_unpack(d,value):
    maximum=sum((ref[-1]-d['completed_model_data']['T0_s']+100)//100+1 for ref in d['completed_model_data']['baseline_eta_s'])
    if not isinstance(value,str) or len(value)>maximum*30:raise ValueError('Invalid dispatch schedule size')
    dec=zlib.decompressobj();raw=dec.decompress(base64.b64decode(value,validate=True),maximum*20+1)
    if not dec.eof or dec.unused_data or not raw or len(raw)>maximum*20 or len(raw)%20:raise ValueError('Incomplete dispatch table')
    return np.frombuffer(raw,dtype='<i4').reshape(-1,5)

def calendar_report(d,jobs,obj,ref=None):
    ends=calendar_check_schedule(d,jobs)
    if ref is None:initial,ref=calendar_reference(d)
    else:initial,ref=ref
    if np.max(abs(initial-np.asarray(d['completed_model_data']['initial_queues'])))>1e-6:raise ArithmeticError('Initial OD queues differ from the source normal timetable')
    s=calendar_eval(d,jobs)
    if any(np.any(s['endpoint'][r,eta]>ref[r,eta]+1e-6) for r,eta in ends.items()):raise ArithmeticError('Regular schedule recovered before the physical queues')
    if not math.isfinite(obj) or abs(obj+s['cost'])>1e-4:raise ArithmeticError('Reported objective disagrees with all physical costs')
    return dict(passed=True,model_variant='coupled_extension',finite_gurobi_model=False,variables=s['positive']+len(jobs),constraints=s['positive']+len(jobs),
                variables_are_lower_bound=True,constraints_are_lower_bound=True,individual_headway_decisions=len(jobs),actual_station_visits=s['events'],
                positive_preboarding_od_states=s['positive'],objective_recomputed=-s['cost'],max_load=s['peak'],
                count_semantics='Finite lower bound counts one physical headway and its discrete recursion per dispatched service, plus observed positive preboarding queues and their separate balances. The direct decision audit separately counts only intervals with two fully validated alternate schedules. Trainset identities follow mandatory FIFO and are excluded from the direct count.',
                method='Source FIFO, dispatch epochs, safety at each station, closed edge, every four-market passenger balance and both normal passenger-queue and timetable recovery criteria.')

def calendar_check(d,candidate):
    try:return calendar_report(d,calendar_unpack(d,candidate['rail_primal']),float(candidate['objective']))
    except ArithmeticError as exc:return dict(passed=False,violations=[str(exc)],method='calendar timetable and original OD equations')
    except (KeyError,ValueError,TypeError,zlib.error) as exc:return dict(passed=False,error=str(exc),method='calendar timetable and original OD equations')

def calendar_solve(d,time_limit=3600,calibrate=False):
    start=time.monotonic();cap=d['case_study'];z=d['completed_model_data'];calibration={}
    if calibrate:
        cap['train_capacity_passengers']=100000
        for h in ((200,200),(250,250),(300,300),(350,300)):
            initial,ref=calendar_reference(d);z['initial_queues']=initial.tolist()
            jobs=rail_plan(d,h)
            if jobs is None:continue
            peak=calendar_eval(d,jobs)['peak'];cap['train_capacity_passengers']=max(1,math.ceil(peak*.985))
            initial,ref=calendar_reference(d);z['initial_queues']=initial.tolist()
            if calendar_cut(d,jobs,ref) is not None:
                calibration=dict(headways=h,uncapped_peak=peak,train_capacity=cap['train_capacity_passengers']);break
            cap['train_capacity_passengers']=100000
        else:raise ValueError('No recovered seed policy for inverse calibration')
    else:
        initial,ref=calendar_reference(d)
        if np.max(abs(initial-np.asarray(z['initial_queues'])))>1e-6:raise ArithmeticError('Invalid frozen initial queues')
    best=None;results=[];alt_evidence=None
    for policy in RAIL_POLICIES:
        if time.monotonic()-start>=time_limit-60:break
        jobs=rail_plan(d,policy);trial=calendar_cut(d,jobs,ref);results.append(dict(headways=policy,recovered=trial is not None,objective=-trial[1]['cost'] if trial else None))
        if trial is not None and (best is None or trial[1]['cost']<best[1]['cost']):best=trial
        if trial is not None and policy==(250,250):
            alt,changed=calendar_alternative(trial[0]);summary=calendar_eval(d,alt)
            original=calendar_report(d,trial[0],-trial[1]['cost'],(initial,ref));other=calendar_report(d,alt,-summary['cost'],(initial,ref))
            if original['passed'] and other['passed']:alt_evidence=dict(headways=policy,changed_individual_headways=changed,base_objective=original['objective_recomputed'],alternate_objective=other['objective_recomputed'],base_services=len(alt))
    if best is None:raise ValueError('No recovered schedule')
    if alt_evidence is None:raise ValueError('The two physical schedules needed for the headway audit were not recovered')
    jobs,full=best;obj=-full['cost'];check=calendar_report(d,jobs,obj,(initial,ref))
    return dict(status='feasible_not_proven_optimal',objective=obj,rail_primal=calendar_pack(jobs),validation=check,model_variant='coupled_extension',proven_optimal=False,best_bound=None,
                configured_time_limit_seconds=3600,inverse_capacity_calibration=calibration,tested_policies=results,alternative_headway_evidence=alt_evidence,
                solver_metadata=dict(raw_status='feasible_policy_search',method='Original twelve two-direction headway policies',elapsed_seconds=time.monotonic()-start,
                source_count_lower_bounds=dict(variables=check['variables'],constraints=check['constraints']),finite_gurobi_model=False))


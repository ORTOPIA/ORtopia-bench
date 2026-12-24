"""Angle and generation search for the preventive AC model, in MW/Mvar."""
import gzip,json,math
from pathlib import Path
import numpy as np
D=Path(__file__).resolve().parent
def write(name,obj):
    (D/name).write_text(json.dumps(obj,indent=2,allow_nan=False)+'\n')
def main():
    data=json.loads(gzip.decompress((D/'instance.json.gz').read_bytes()))
    buses,gens,edges=(np.asarray(data[k],dtype=float) for k in ('buses','generators','lines'))
    n,m=len(buses),len(edges); o=edges[:,1].astype(int);t=edges[:,2].astype(int)
    loc=gens[:,1].astype(int);vol=buses[:,7]
    # The archive represents each angle as an integer in units of 10^-8 radians.
    unit=1e-8
    theta=np.rint(np.deg2rad(buses[:,8]-buses[0,8])/unit).astype(np.int32)
    y=1/(edges[:,3]+1j*edges[:,4]);gg=y.real*100;bb=y.imag*100;ch=50*edges[:,5]
    vv=vol[o]*vol[t];vo=vol[o]**2;vt=vol[t]**2
    def bus_sum(ix,am):return np.bincount(ix,weights=am,minlength=n)
    qmin=bus_sum(loc,gens[:,6]);qmax=bus_sum(loc,gens[:,7])
    limits=[(edges[:,j]*vol[o],edges[:,j]*vol[t]) for j in (6,7)]
    def evaluate(angle,pg,k=None):
        diff=(angle[o].astype(np.int64)-angle[t])*unit
        cs=np.cos(diff)*vv;sn=np.sin(diff)*vv
        po=gg*(vo-cs)-bb*sn;pt=gg*(vt-cs)+bb*sn
        qo=-(bb+ch)*vo+bb*cs-gg*sn;qt=-(bb+ch)*vt+bb*cs+gg*sn
        if k is not None:po[k]=pt[k]=qo[k]=qt[k]=0
        lim=limits[k is not None]
        flow=bus_sum(o,po)+bus_sum(t,pt)
        required_q=buses[:,5]+bus_sum(o,qo)+bus_sum(t,qt)-buses[:,6]*vol**2
        rp=bus_sum(loc,pg)-buses[:,4]-flow
        rq=np.clip(required_q,qmin,qmax)-required_q
        ol=np.maximum(np.hypot(po,qo)-lim[0],0);dl=np.maximum(np.hypot(pt,qt)-lim[1],0)
        penalty=100*(rp@rp+rq@rq+ol@ol+dl@dl)
        return float(penalty),rp,(po-pt)/2,rq
    initial=np.clip(gens[:,2],gens[:,4],gens[:,5])
    def cost(pg):return float(gens[:,8]@pg+sum(gens[:,9]))
    # Factor the grounded historical Laplacian once, keeping only one case in memory per search.
    adm=(-bb)*vv*np.cos((theta[o]-theta[t])*unit)
    assert np.all(adm>0)
    lap=np.zeros((n,n))
    for i,j,yij in zip(o,t,adm):
        lap[i,i]+=yij;lap[j,j]+=yij;lap[i,j]-=yij;lap[j,i]-=yij
    inverse=np.zeros_like(lap);inverse[1:,1:]=np.linalg.inv(lap[1:,1:])
    del lap
    base=theta.copy();pg=initial.copy()
    raw_base=evaluate(theta,pg)[0]
    design=cost(pg)+2*raw_base
    # Redispatch toward the economic stack, while re-solving a lossless tangent
    # flow and testing the true AC objective. Base and post states share Pg.
    for outer in range(4):
        terminal=np.array(gens[:,4]);need=float(pg.sum()-terminal.sum())
        for g in np.argsort(gens[:,8],kind='stable'):
            step=min(need,gens[g,5]-terminal[g]);terminal[g]+=step;need-=step
        change=terminal-pg
        anglechange=inverse@bus_sum(loc,change)
        oldp=pg.copy();oldv=base.copy()
        for scale in (1.,.5,.25,.125,.0625,.03,.015,.0075):
            newp=np.clip(oldp+scale*change,gens[:,4],gens[:,5])
            newv=oldv+np.rint(scale*anglechange/unit).astype(np.int32)
            val=cost(newp)+2*evaluate(newv,newp)[0]
            if val<design:design=val;pg=newp;base=newv
        # Correct the active balance residual; total loss remains in the reference component.
        _,res,_,_=evaluate(base,pg)
        corr=inverse@(res-res.mean())
        oldv=base.copy()
        for scale in (1.,.6,.3,.15):
            newv=oldv+np.rint(scale*corr/unit).astype(np.int32)
            val=cost(pg)+2*evaluate(newv,pg)[0]
            if val<design:design=val;base=newv
    # Damped reactive-voltage and active-angle updates. Keep the best base
    # objective and test every accepted step against the polar equations.
    def set_voltage(value):
        nonlocal vol,vv,vo,vt,limits
        vol=value
        vv=vol[o]*vol[t];vo=vol[o]**2;vt=vol[t]**2
        limits=[(edges[:,j]*vol[o],edges[:,j]*vol[t]) for j in (6,7)]
    lap=np.zeros((n,n))
    for i,j,weight in zip(o,t,adm):
        lap[i,i]+=weight;lap[j,j]+=weight;lap[i,j]-=weight;lap[j,i]-=weight
    lap.flat[::n+1]+=np.where(qmax>qmin,5000.,2.)
    voltage_inverse=np.linalg.inv(lap)
    del lap
    for iteration in range(45):
        previous=design
        _,res,_,react=evaluate(base,pg)
        old_voltage=vol.copy()
        dv=voltage_inverse@react
        best=old_voltage
        for scale in (1.,.6,.3,.1):
            trial=np.clip(old_voltage+scale*dv,buses[:,9],buses[:,10])
            set_voltage(trial)
            candidate=cost(pg)+2*evaluate(base,pg)[0]
            if candidate<design:design=candidate;best=trial
        set_voltage(best)
        _,res,_,_=evaluate(base,pg)
        trial=pg.copy()
        for g,node in enumerate(loc):
            updated=np.clip(trial[g]-res[node]-gens[g,8]/400.,gens[g,4],gens[g,5])
            res[node]+=updated-trial[g];trial[g]=updated
        candidate=cost(trial)+2*evaluate(base,trial)[0]
        if candidate<design:pg=trial;design=candidate
        _,res,_,_=evaluate(base,pg)
        oldv=base.copy();da=inverse@(res-res.mean())
        for scale in (1.,.6,.25,.08):
            trial=oldv+np.rint(scale*da/unit).astype(np.int32)
            candidate=cost(pg)+2*evaluate(trial,pg)[0]
            if candidate<design:base=trial;design=candidate
        if previous-design<.01:break
    set_voltage(np.clip(np.round(vol,10),buses[:,9],buses[:,10]))
    # Use six decimal places for the archived MW plan, with box enforcement.
    pg=np.clip(np.round(pg,6),gens[:,4],gens[:,5])
    base_cost,_,flows,_=evaluate(base,pg)
    values=[];untouched=[];improved=0;changed_angles=0;block=[];parts=[]
    for k,(i,j) in enumerate(zip(o,t)):
        val=evaluate(base,pg,k)[0];untouched.append(val)
        best=np.zeros(n,dtype=np.int32)
        h=inverse[:,i]-inverse[:,j]
        denom=1-adm[k]*(h[i]-h[j])
        if denom>1e-7:
            direction=h*(flows[k]/denom)
            for scale in (1.,.8,.55,.3,.1):
                shift=np.rint(scale*direction/unit)
                if max(abs(shift))>50_000_000:continue
                trial=shift.astype(np.int32)
                objective=evaluate(base+trial,pg,k)[0]
                if objective<val:best=trial;val=objective
        values.append(val);improved+=val<untouched[-1];changed_angles+=int(np.count_nonzero(best))
        # Column-wise deltas in node order compress well, with exact integer recovery.
        block.append(np.diff(best,prepend=np.int32(0)).astype('<i4'))
        if len(block)==128 or k==m-1:
            name=f'angles-{len(parts):02}.i32.gz'
            (D/name).write_bytes(gzip.compress(np.asarray(block,dtype='<i4').tobytes(),compresslevel=6,mtime=0))
            parts.append(name);block=[]
    answer=dict(base_angles_1e8_rad=base.tolist(),pre_and_post_active_generation_MW=pg.tolist(),post_angle_delta_shards=parts,
                rows_per_shard=128,scalar_format='little-endian int32, row-major; cumulative sum across each row recovers corrections to base angles',
                reference_index=0,frequency_drop_hz=0,controller_deviations=0,bus_voltage_pu=vol.tolist(),voltage_magnitudes='use the archived preventive bus_voltage_pu in all conditions',
                shunts='fixed to published Bs',reactive_policy='At each bus, clamp required aggregate reactive generation to summed Q bounds; starting from individual minima fill in ascending source-row order.',
                derived='Equations (15)-(19) define all terminal powers, (22)-(23) define signed balance slacks, and each rating slack equals its positive-part excess.')
    write('solution.json',answer)
    write('solver-stats.json',dict(scenarios=m,changed_post_controls=improved,changed_post_angles=changed_angles,starting_base_penalty=raw_base,
         baseline_after_redispatch=cost(pg)+base_cost+sum(untouched)/m,generation_cost=cost(pg),base_penalty=base_cost,
         mean_post_penalty=sum(values)/m,objective=cost(pg)+base_cost+sum(values)/m))
    print('solved',m,improved,changed_angles,cost(pg)+base_cost+sum(values)/m,flush=True)
if __name__=='__main__': main()

"""Improve every post state via bounded local AC voltage and angle updates."""
from pathlib import Path
import gzip,json,numpy as np
root=Path(__file__).resolve().parent
T=json.loads(gzip.decompress((root/'instance.json.gz').read_bytes()))
s=json.loads((root/'solution.json').read_bytes());stats=json.loads((root/'solver-stats.json').read_bytes())
B,G,E=(np.array(T[n],float) for n in ('buses','generators','lines'))
n=len(B);m=len(E);src=E[:,1].astype(int);dst=E[:,2].astype(int);gb=G[:,1].astype(int)
base=np.asarray(s['base_angles_1e8_rad'],dtype=np.int64);vbase=np.asarray(s['bus_voltage_pu'])
summ=lambda i,w:np.bincount(i,weights=w,minlength=n)
pg=summ(gb,np.array(s['pre_and_post_active_generation_MW']))
lo=summ(gb,G[:,6]);hi=summ(gb,G[:,7]);controlled=np.zeros(n,bool);controlled[gb]=True
y=100/(E[:,3]+1j*E[:,4]);cap=50*E[:,5]
neighbours=[set() for _ in range(n)]
for a,b in zip(src,dst):neighbours[a].add(b);neighbours[b].add(a)
records=[];pen=[];improved=0;voltages=0;angles=0
for block,name in enumerate(s['post_angle_delta_shards']):
    first=block*s['rows_per_shard']
    rows=np.frombuffer(gzip.decompress((root/name).read_bytes()),dtype='<i4').reshape(-1,n).cumsum(axis=1,dtype=np.int64)
    for k,shift in enumerate(rows,first):
        # Only a two-hop neighborhood moves in this improvement heuristic.
        active={src[k],dst[k]}
        for _ in range(2):active|=set.union(*(neighbours[z] for z in active))
        ids=np.array(sorted(active));t0=base+shift;dv=np.zeros(n,dtype=np.int64);dt=dv.copy()
        diag=summ(src,-y.imag)+summ(dst,-y.imag)
        diag[src[k]]+=y.imag[k];diag[dst[k]]+=y.imag[k];diag=np.maximum(diag,100.)
        def evaluate(dt,dv):
            mag=vbase+dv*1e-8
            vv=mag*np.exp(1j*(t0+dt)*1e-8)
            ser=y*(vv[src]-vv[dst])
            so=vv[src]*np.conj(ser+1j*cap*vv[src]);sd=vv[dst]*np.conj(-ser+1j*cap*vv[dst])
            so[k]=sd[k]=0
            rp=pg-B[:,4]-summ(src,so.real)-summ(dst,sd.real)
            req=B[:,5]-B[:,6]*mag**2+summ(src,so.imag)+summ(dst,sd.imag)
            rq=np.clip(req,lo,hi)-req
            ol=np.maximum(abs(so)-E[:,7]*mag[src],0);dl=np.maximum(abs(sd)-E[:,7]*mag[dst],0)
            return 100*(rp@rp+rq@rq+ol@ol+dl@dl),rp,rq
        val,rp,rq=evaluate(dt,dv);start=val;rate=.65
        for _ in range(35):
            nxt=dt.copy();nv=dv.copy()
            nxt[ids]+=np.rint(rate*rp[ids]/diag[ids]*1e8).astype(np.int64);nxt[0]=0
            nv[ids]+=np.rint(rate*rq[ids]/diag[ids]*1e8).astype(np.int64)
            nv=np.maximum(np.ceil((B[:,9]-vbase)*1e8+.001).astype(np.int64),np.minimum(np.floor((B[:,10]-vbase)*1e8-.001).astype(np.int64),nv))
            outside=np.ones(n,bool);outside[ids]=False;nv[controlled|outside]=0
            # The unchanged starting voltage is feasible even at a bound.
            nv[np.abs(dv)+np.abs(rq)<1e-14]=0
            if np.array_equal(dt,nxt) and np.array_equal(dv,nv):break
            cand,pr,qr=evaluate(nxt,nv)
            if cand<val:
                dt,dv=nxt,nv;rp,rq=pr,qr
                if val-cand<1e-7:val=cand;break
                val=cand
            else:
                rate*=.5
                if rate<.015:break
        adjusted=np.flatnonzero((dt!=0)|(dv!=0));records.append([[int(i),int(dt[i]),int(dv[i])] for i in adjusted])
        pen.append(float(val));improved+=int(val<start-1e-6);voltages+=np.count_nonzero(dv);angles+=np.count_nonzero(dt)
(root/'post-adjustments.json.gz').write_bytes(gzip.compress(json.dumps(records,separators=(',',':')).encode(),mtime=0))
s['voltage_magnitudes']='bus_voltage_pu plus the archived per-condition corrections in post-adjustments.json.gz';s['post_adjustments']='post-adjustments.json.gz';s['post_adjustments_units']='Per outage: [bus_index, extra angle in 1e-8 rad, extra magnitude in 1e-8 pu]; generator buses keep preventive magnitudes.'
(root/'solution.json').write_text(json.dumps(s,indent=2)+'\n')
old=stats['objective'];stats.update(before_local_correction=old,mean_post_penalty=sum(pen)/m,local_improved_states=improved,
   added_local_angles=int(angles),added_local_magnitudes=int(voltages))
stats['objective']=stats['generation_cost']+stats['base_penalty']+stats['mean_post_penalty']
assert stats['objective']<=old+.01
(root/'solver-stats.json').write_text(json.dumps(stats,indent=2)+'\n')
print('local correction',stats['objective'],improved,flush=True)

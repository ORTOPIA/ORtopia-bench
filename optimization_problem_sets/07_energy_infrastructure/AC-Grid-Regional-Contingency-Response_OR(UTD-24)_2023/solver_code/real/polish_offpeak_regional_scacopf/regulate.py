"""Refine the saved AC states by switching saturated voltage regulators to exact reactive-limit response."""
from pathlib import Path
import gzip,json,math
import numpy as np
from scipy.sparse.csgraph import connected_components
from case_math import (D,T,B,E,U,events,n,m,ref,f,t,gi,area,gen_bus,pq,Y,V,diags,coo_matrix,bmat,splu,
                       ff,ft,tf,tt,a0,v0,flo,cei,p0,lo0,hi0,at,evaluating,base_cost,base)
S=json.loads((D/'solution.json').read_bytes())
old_stats=json.loads((D/'solver-stats.json').read_bytes())
def reactive_score(ang_i,vol_i,pg,lo,hi,out):
    # Native Q/V response: all surviving units on a low-voltage bus are at Qmax;
    # all on a high-voltage bus are at Qmin. Equality leaves their Q unconstrained.
    qlo=lo.copy();qhi=hi.copy();down=vol_i<v0;up=vol_i>v0
    qlo[down]=hi[down];qhi[up]=lo[up]
    return evaluating(ang_i*1e-8,vol_i*1e-8,pg,qlo,qhi,out,True)
def run():
    improvements=0;total=0.
    for start in range(0,len(events),64):
        filename=D/f'states-{start//64:02}.i32.gz'
        rows=np.frombuffer(gzip.decompress(filename.read_bytes()),dtype='<i4').reshape(-1,2,n).copy()
        for h,(da,dv) in enumerate(rows):
            idx=start+h;kind,j=events[idx];out=j if kind=='branch' else -1
            aa=a0+da;vm=v0+dv;lo=lo0.copy();hi=hi0.copy();pg=p0.copy()
            if out<0:
                d=S['delta_microMW'][idx]/1e6
                match=area[gi]==area[gi[j]]
                pg[match]=np.clip(pg[match]+U[match,8]*d,U[match,4],U[match,5])
                pg[j]=0;lo[gi[j]]-=U[j,6];hi[gi[j]]-=U[j,7]
            score,P,Q=reactive_score(aa,vm,pg,lo,hi,out);old=score
            if score<120000:
                total+=score;continue
            net=Y
            if out>=0:
                a,b=f[j],t[j]
                net=Y-coo_matrix(([ff[j],ft[j],tf[j],tt[j]],([a,a,b,b],[a,b,a,b])),shape=(n,n)).tocsc()
            # Remove one phase gauge per electrical island; retain all balance rows in actual scoring.
            groups,labels=connected_components(abs(net),directed=False)
            gauges={ref}
            if groups>1:
                for lab in set(labels)-{labels[ref]}:gauges.add(np.flatnonzero(labels==lab)[0])
            free=np.array([i for i in range(n) if i not in gauges])
            # Remove a PQ magnitude at a floating island reference if necessary; its mismatch is still penalized.
            for it in range(4):
                release=gen_bus & ((abs(Q)>.002)|(vm!=v0))
                magn=np.flatnonzero((~gen_bus|release)&~np.isin(np.arange(n),list(gauges)))
                v=vm*1e-8*np.exp(1j*aa*1e-8);dvmat=diags(v);vn=diags(v/abs(v));cur=diags(net@v)
                Jt=(1j*dvmat@(cur-net@dvmat).conj()).tocsc();Jv=(dvmat@(net@vn).conj()+cur.conj()@vn).tocsc()
                jac=bmat([[Jt[free,:][:,free].real,Jv[free,:][:,magn].real],[Jt[magn,:][:,free].imag,Jv[magn,:][:,magn].imag]],format='csc')
                try:delta=splu(jac).solve(np.r_[P[free],Q[magn]]/100)
                except RuntimeError:break
                if not np.all(np.isfinite(delta)):break
                moved=False
                for step in (1.,.5,.2,.08):
                    a2=aa.copy();v2=vm.copy()
                    a2[free]+=np.rint(step*1e8*np.clip(delta[:len(free)],-.15,.15)).astype(np.int32)
                    v2[magn]=np.clip(v2[magn]+np.rint(step*1e8*np.clip(delta[len(free):],-.025,.025)),flo[magn],cei[magn])
                    z,R,I=reactive_score(a2,v2,pg,lo,hi,out)
                    if z<score-1e-5:
                        aa,vm,P,Q,score=a2,v2,R,I,z;moved=True;break
                if not moved:break
            if score<old-1e-5:improvements+=1
            rows[h,0]=aa-a0;rows[h,1]=vm-v0;total+=score
        tmp=filename.with_suffix('.tmp');tmp.write_bytes(gzip.compress(rows.tobytes(),compresslevel=5,mtime=0));tmp.replace(filename)
    old_stats.update(second_attempt_objective=old_stats['objective'],reactive_regulation_improved_states=improvements,
                     post_penalty_mean=total/len(events),objective=base_cost+.5*(base+total/len(events)))
    S['lift']='For a post-case bus below its base voltage use each surviving Q upper bound; above its base voltage use each lower bound. At equal voltage and in the base case clamp the required bus Q to the surviving interval, then allocate residual above the individual lower bounds in source order. Apply affine clipped MW response in affected areas and zero outaged units. Evaluate full AC terminal flows, sign-split bus residuals and shared maximum terminal overload, split cheapest penalty blocks first. Outaged branch penalty blocks and switchable shunts zero; interpolate the submitted base MW on the archived cost samples.'
    (D/'solution.json').write_text(json.dumps(S,separators=(',',':'))+'\n')
    (D/'solver-stats.json').write_text(json.dumps(old_stats,indent=2)+'\n');print(old_stats,flush=True)
run()
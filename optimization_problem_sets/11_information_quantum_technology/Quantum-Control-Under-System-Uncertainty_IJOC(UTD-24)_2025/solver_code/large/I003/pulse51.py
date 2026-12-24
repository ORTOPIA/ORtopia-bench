"""P0056 large. Symmetric high-frequency pulse schedules on the original Euler grid."""
import os,sys,time,hashlib,json
from pathlib import Path
for key in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:os.environ[key]='1'
import numpy as np
if 'OR_PROBLEM'in os.environ:sys.path.insert(0,str(Path(os.environ['OR_PROBLEM'])/'solver_code'))
import pulse31 as lp

def relaxed(base):
    # Search a segment-average model. The variance for either drive, with
    # u+v fixed, is min(u*v,(1-u)*(1-v)). Fast switching approximates the
    # same normalized unitary endpoint and increases the Euler norm.
    def eval_avg(x,m):
        loss,grad=base(x,m);n=len(m)
        u,v=x[:n],x[n:]
        high=u+v>1
        var=np.where(high,(1-u)*(1-v),u*v)
        coeff=.5*np.sum(lp.steps[:,:2]**2,axis=1)
        shift=coeff*float(var@m);gain=np.exp(shift)
        dvar=np.r_[(v-high)*m,(u-high)*m]
        result=1-(1-loss)*gain
        deriv=gain[:,None]*grad-((1-result)*coeff)[:,None]*dvar[None,:]
        return result,deriv
    return eval_avg

def schedule(x,m,phase=.5):
    # A mirrored sequence on each segment cancels first-order ordering
    # moments; each half keeps exactly the requested sum, up to roundoff.
    full=np.empty((2,m.sum()))
    at=0
    for (u,v),size in zip(x.T,m):
        delta=u+v-1
        a=max(0.,delta);b=min(1.,1.+delta)
        h=size//2
        if b==a or h==0:
            full[:,at:at+size]=np.asarray([u,v])[:,None];at+=size;continue
        ratio=np.clip((u-a)/(b-a),0,1)
        level=h*ratio
        count=round(level)
        seq=np.diff(np.floor(np.arange(h+1,dtype=float)*count/h+phase))
        rem=level-count
        if rem:
            locs=np.flatnonzero(seq==(0 if rem>0 else 1))
            seq[locs[len(locs)//2]]+=rem
        y=a+(b-a)*seq
        if size%2:y=np.r_[y,u,y[::-1]]
        else:y=np.r_[y,y[::-1]]
        full[0,at:at+size]=y
        full[1,at:at+size]=np.clip(1+delta-y,0,1)
        assert max(abs(y.mean()-u),abs(full[1,at:at+size].mean()-v))<1.e-10
        at+=size
    return full

def replay(d,F):
    doc=dict(pulse_schedule=lp.pt.pulse_pack(F),objective_value=0.,risk_threshold=0.,risk_excess=[0.,0.,0.])
    loss=np.asarray(lp.pt.pulse_check(d,doc)['scenario_losses'])
    tau,ex,risk,_=lp.pt.pulse_risk(d,loss)
    value=float(d['alpha']*np.asarray(d['p'])@loss+(1-d['alpha'])*risk+d['theta']*np.sum((F.sum(axis=0)-1)**2))
    doc.update(objective_value=value,risk_threshold=tau,risk_excess=ex.tolist())
    rep=lp.pt.pulse_check(d,doc)
    assert rep['passed'] and rep['max_violation']<1.e-10 and abs(rep['objective_recomputed']-value)<1.e-11
    return doc,loss

def solve(d,dest,end):
    lp.setup(d);original=lp.fast
    lp.fast=relaxed(original)
    try:
        x=np.array([1.,.54,.50,.63,.62,.47,.57,.04]);u=np.array([x,1.-x])
        best=np.inf
        for h in (8,16,32,64,128):
            if time.monotonic()>end-5:break
            if u.shape[1]!=h:u=np.repeat(u,2,axis=1)
            m=lp.lengths(h)
            val,u,l=lp.local(u,m,end-3,240)
            print('segment model',h,val,l,flush=True)
            if h<16 and end-time.monotonic()>8:continue
            for phase in ([.5,.25,.75]if h>=64 else [.5]):
                if time.monotonic()>end-3:break
                pulse=schedule(u,m,phase)
                doc,loss=replay(d,pulse)
                value=doc['objective_value']
                print('actual replay',h,phase,value,loss,flush=True)
                if value<best:
                    best=value
                    tmp=dest.with_suffix('.new.json')
                    tmp.write_text(json.dumps(doc,allow_nan=False));tmp.replace(dest)
    finally:lp.fast=original

def main():
    name,src,dest,secs=sys.argv[1:]
    assert name=='P0056-large'
    raw=Path(src).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='3a1caccb92ddcd1a5ff1b8b3eab656e491ededb5bfd93821e618297b6165d295'
    stop=min(float(os.getenv('OR_UNTIL','inf')),time.monotonic()+float(secs))-5
    sys.path.insert(0,str(Path(src).parent/'solver_code'))
    try:solve(json.loads(raw),Path(dest),stop)
    except TimeoutError:assert Path(dest).exists()
if __name__=='__main__':main()


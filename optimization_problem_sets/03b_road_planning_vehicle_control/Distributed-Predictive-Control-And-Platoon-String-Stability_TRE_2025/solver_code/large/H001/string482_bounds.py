"""Integer terminal balancing, robust tube replay and a full-horizon variation lower bound."""
import time
import numpy as np
import string482 as m
from core import save
DEN=2*m.SD


def sqrt_up(v):
    q=np.sqrt(v.astype(np.float64)).astype(np.int64)
    q-=q*q>v
    if np.any(q*q>v) or np.any((q+1)*(q+1)<=v):raise ValueError('Square-root bracket')
    return q+(q*q!=v)


def terminal_total(a):
    _,p,_=m.pattern();area=int(p.sum());hist=int(a['history256'][0])*(32*m.E//256)
    if hist%area:raise ValueError('Acceleration basis must allow rational terminal correction')
    data=a['assumed_block_accel128'].astype('i8')
    return int(data[:,0].sum()+data[:,1].sum()-hist//area)


def balanced(a,rng,j,best=None):
    ref=a['assumed_block_accel128'].astype('i8');n=len(ref);target=terminal_total(a)
    if best is not None and j%3:
        b=best.astype('i8').copy();nchange=max(1,n//(8+(j%17)*16))
        ix=rng.choice(n,nchange,replace=False);jx=(ix+rng.integers(1,min(n,1+j%16)+1,nchange))%n
        delta=rng.integers(-5,6,nchange);inc=np.zeros(n,'i8');np.add.at(inc,ix,delta);np.add.at(inc,jx,-delta)
        b=np.clip(b+inc,-255,255)
    else:
        mix=(j%8)/16;preferred=(5*ref[:,1]-ref[:,0])/2;own=2*ref[:,2]
        b=np.rint((1-mix)*preferred+mix*own).astype('i8')
        if j%4:b+=rng.integers(-3,4,n)
        b=np.clip(b,-255,255)
    while target!=int(b.sum()):
        delta=target-int(b.sum());sg=1 if delta>0 else -1
        # Vary the location of the terminal correction along the drive.
        index=np.flatnonzero(b*sg<255)
        if not len(index):raise ValueError('Unable to balance terminal state')
        if j%3==1:index=index[::-1]
        elif j%3==2:rng.shuffle(index)
        k=min(len(index),abs(delta));b[index[:k]]+=sg
    return b.astype('i2')


def certified(d,a,b,cache=None):
    T=d['stages'];pulse,pp,vv=m.pattern();A=a['assumed_block_accel128'].astype('i8')
    if b.shape!=(len(A),) or b.dtype.kind not in 'iu' or np.any(abs(b.astype('i8'))>256):raise ValueError('Invalid control')
    b=b.astype('i8');out=lambda shape:np.r_[(b[:,None]*shape).ravel(),0]
    u=out(pulse)[:-1];p=out(pp);v=out(vv)
    if abs(v).max()>2048 or abs(u).max()>256:raise ValueError('Nominal tube input or speed bounds')
    baseline=np.arange(T+1,dtype='i8')*(12*m.E//16);pos=baseline+p
    if pos.min()< -2*m.E or pos.max()>baseline[-1]+2*m.E:raise ValueError('Road corridor')
    if cache is None:cache=m.forecasts(d,a)
    pre,pre_v,sf=cache
    err=p+24*v-pre[:,0]-pre[:,1]
    si=32*err+int(a['history256'][0])*(32*m.E//256)+np.cumsum(err);s=3*sf-4*si
    if s[-1]!=0 or b.sum()!=terminal_total(a):raise ValueError('Terminal CSS')
    dif=v[:-1]-2*pre_v[:-1,2];coord1=p[:-1]-2*pre[:-1,2]+8*dif;coord2=32*dif
    norms=sqrt_up(256*(coord1**2+coord2**2))
    upper=int(abs(s[:-1]).sum())+int(abs(u).sum())*(DEN//2048)+int(norms.sum())*(DEN//(16*m.E))
    # Dual multiplier of the identity u=ua+(dv_next-dv)/dt. The change in
    # lambda is paid by 2|dv| from the state norm. The last multiplier is zero.
    own=(A[:,2,None]*pulse).ravel();l=np.sign(own);l[1:][l[:-1]*l[1:]<0]=0;l[-1]=0
    if abs(np.diff(l)).max()>1:raise ValueError('Dual violates velocity support')
    lower=int(abs(s[0]))+int(np.sum(l*own))*(DEN//(8*128))
    # s is in 1/SD units. The first absolute sliding cost is |s0|/(2 SD).
    if not 0<=lower<=upper:raise ValueError('Invalid global cost interval')
    g,um,pm,vm=m.tube(d,a)
    if (um,pm,vm)!=(1.,2.,.5):raise ValueError('Tightened tube changed')
    initial=g@(a['actual_error_generators256']/256);correction=np.asarray(d['feedback'])@initial
    cmd=u[0]/256+correction;disturb=float(a['disturbance256'])/256
    if abs(cmd)>a['actual_input_half'] or abs(disturb)>d['disturbance_radius']:raise ValueError('Actual step outside domains')
    Acl=np.array([[1.,m.DT],[0.,1.]])+np.outer([0.,m.DT],d['feedback'])
    after=Acl@initial+np.array([0.,m.DT*disturb]);coeff=np.linalg.solve(g,after)
    if np.max(abs(coeff))>1:raise ValueError('Actual feedback left invariant tube')
    return lower,upper,dict(terminal_css_numerator=int(s[-1]),active_inputs=int((u!=0).sum()),first_actual_input=float(cmd),
           next_tube_coefficients=coeff.tolist(),terminal_virtual_input=0.,first_lower_sliding_ticks=int(abs(s[0])))


def replay(d,a,sol):
    if sol is None:return dict(passed=False)
    low,high,extra=certified(d,a,sol['block_control256'])
    return dict(passed=True,objective=high/DEN,upper_bound=high/DEN,lower_bound=low/DEN,lower_ticks=low,upper_ticks=high,denominator=DEN,
         upper_source='Admissible full-horizon feedforward accelerations, exact integer dynamics and terminal CSS with outward-rounded original weighted state norms.',
         lower_source='Source state norm dominates twice the speed error; a telescoping sign dual bounds total tracking and effort over every continuous admissible plan, plus fixed initial CSS cost.',
         model_scope='Original local (14) at one nonstationary snapshot, including one online feedback move and the terminal shift (16)-(17).',**extra)


def search(d,a,root,model):
    model.Params.TimeLimit=min(420.,model.Params.TimeLimit);rng=np.random.default_rng(482212);j=0;best=None;val=None;cache=m.forecasts(d,a)
    def step():
        nonlocal j,best,val
        b=balanced(a,rng,j,best);lo,hi,_=certified(d,a,b,cache)
        if val is None or hi<val:
            best=b;val=hi
            with (root/'budget-checkpoint.pending').open('wb') as f:np.savez(f,__objective__=hi/DEN,block_control256=best)
            (root/'budget-checkpoint.pending').replace(root/'budget-checkpoint.npz')
        j+=1;save(root/'algorithm-progress.json',dict(real_trajectories=j,lower_ticks=lo,upper_ticks=val,time=time.time()))
    def run(when):
        if when=='before':step();return
        while True:step()
    return run

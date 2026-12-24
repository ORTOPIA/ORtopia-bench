from api import *
import numpy as np
from scipy.special import expit
from scipy.optimize import minimize

def run():
    T=int(x['T']);S=int(x['controller_states']);I=len(x['items']);H=len(x['hypotheses'])
    assert S==H==8 and T==sum(k['views'] for k in x['items'])
    views=np.array([k['views']/T for k in x['items']])
    context=np.array([k['context'] for k in x['items']])
    a,b,c=np.array(x['component_parameters'])[np.array(x['hypotheses'])].transpose(2,0,1)
    lo=float(x['price_lower']);hi=float(x['price_upper'])
    assert np.all(c<0)
    base=a+b*context
    # h-specific per-item p*q is unimodal, derivative sign given by 1+c*p+exp(a+b*z+c*p).
    # Even a controller that knows h before every period cannot do better.
    lower=np.full_like(c,lo);upper=np.full_like(c,hi)
    for _ in range(55):
        m=(lower+upper)*.5
        pos=1+c*m+np.exp(base+c*m)>0
        lower=np.where(pos,m,lower);upper=np.where(pos,upper,m)
    oracle=(upper+lower)*.5
    ub=float((upper*expit(base+c*lower)*views).sum()*T/H)+1.e-5
    least=np.full(I,lo);top=np.full(I,hi)
    for _ in range(55):
        m=(least+top)*.5;q=expit(base+c*m)
        pos=(q*(1+c*m*(1-q))).mean(axis=0)>0
        least=np.where(pos,m,least);top=np.where(pos,top,m)
    static=(least+top)*.5
    hidx=np.arange(H)[:,None,None];sidx=np.arange(S)[None,:,None]
    def mats(price,F):
        q=expit(base[:,None,:]+c[:,None,:]*price)
        K=np.empty((H,S+1,S+1))
        K[:,-1,:]=0; K[:,-1,-1]=1
        for y,prob in enumerate((1-q,q)):
            trans=np.einsum('hsi,sij->hsj',prob*views,np.eye(S)[F[:,:,y]])
            if y: K[:,:S,:S]+=trans
            else: K[:,:S,:S]=trans
        K[:,:S,S]=(q*views*price).sum(axis=2)
        return K,q
    def power(price,F,lengths,grad=False):
        ops=[];stack=[]
        def mult(i,j):
            ops.append((i,j));stack.append(stack[i]@stack[j]);return len(stack)-1
        indices=[];qq=[];root=None
        for p,n in zip(price,lengths):
            mat,q=mats(p,F);qq.append(q)
            i=len(stack);ops.append(None);stack.append(mat);indices.append(i)
            while n:
                if n&1:root=i if root is None else mult(root,i)
                n//=2
                if n:i=mult(i,i)
        value=float(np.mean(stack[root][:,0,S]))
        if not grad:return value
        D=np.zeros((len(stack),H,S+1,S+1))
        D[root,:,0,S]=1/H
        for r in reversed(range(len(ops))):
            if ops[r] is None:continue
            i,j=ops[r]
            D[i]+=D[r]@stack[j].swapaxes(1,2)
            D[j]+=stack[i].swapaxes(1,2)@D[r]
        gradp=np.zeros_like(price); gain=np.zeros((S,I,2,S))
        for n,i in enumerate(indices):
            q=qq[n];p=price[n]
            R=D[i,:,:S,S,None]
            W=D[i,:,:S,:S]-D[i,:,:S,:1]
            Fd=W[hidx,sidx,F[:,:,1]]-W[hidx,sidx,F[:,:,0]]
            gradp[n]=(q*R+c[:,None,:]*q*(1-q)*(R*p+Fd)).sum(axis=0)*views
            for y,prob in enumerate((1-q,q)):
                gain[:,:,y]+=np.einsum('hsi,hsj->sij',prob*views,W)
        gain-=np.take_along_axis(gain,F[:,:,:,None],axis=-1)
        return value,gradp,gain
    def fine(price,F,lengths,it=25):
        def f(v):
            val,g,_=power(v.reshape(price.shape),F,lengths,True)
            return -val,-g.ravel()
        res=minimize(f,price.ravel(),jac=True,method='L-BFGS-B',
                     bounds=[(lo,hi)]*price.size,options=dict(maxiter=it,ftol=1.e-12,gtol=1.e-6,maxcor=8))
        v=res.x.reshape(price.shape)
        return v if -res.fun>power(price,F,lengths) else price
    best=[-math.inf,None,None]
    def submit(price,F,lengths):
        val=power(price,F,lengths)
        if val<=best[0]+1.e-6:return
        assert np.min(price)>=lo and np.max(price)<=hi and F.min()>=0 and F.max()<S and sum(lengths)==T
        # Independently propagate full conditional mass per hypothesis over every time.
        u=np.zeros((H,S));u[:,0]=1.; total=np.zeros(H)
        seg=[];cur=0
        for n,p in zip(lengths,price):
            K,_=mats(p,F)
            assert np.max(abs(K[:,:S,:S].sum(axis=2)-1))<1.e-13
            for _ in range(n):
                total+=(u*K[:,:S,S]).sum(axis=1)
                u=np.einsum('hs,hsj->hj',u,K[:,:S,:S])
            if cur+n>1:seg.append(dict(begin=max(1,cur),end_exclusive=cur+n,by_state=p))
            cur+=n
        err=float(np.max(abs(u.sum(axis=1)-1)))
        assert err<1.e-9 and abs(np.mean(total)-val)<1.e-5
        best[:]=[val,price.copy(),F.copy()]
        save('max',float(total.mean()),dict(F=F,prices=dict(period_0=price[0,0],intervals=seg),objective_value=float(total.mean())),
             ub,False,'Shared finite-state hidden catalogue controller, adjoint optimization and exact-expectation replay, full-information upper bound',
             dict(horizon=T,segments=len(lengths),per_hypothesis_expected_receipts=total,final_mass_error=err,power_replay_difference=abs(val-total.mean())))
    lengths=[T]
    initial=np.broadcast_to(np.arange(S)[:,None,None],(S,I,2)).copy()
    rng=np.random.default_rng(518)
    p=np.broadcast_to(static,(1,S,I)).copy()
    submit(p,initial,lengths)
    for attempt in range(6):
        if left()<90:break
        if attempt<2:
            F=initial.copy()
            p=oracle[rng.permutation(S)].copy()[None]
            p[0,0]=static
        elif attempt<4:
            F=rng.integers(0,S,(S,I,2));F=np.where(rng.random(F.shape)<.92,initial,F)
            p=(static*.6+oracle*.4)[None]
        else:
            F=best[2].copy();p=best[1].copy()
            perturb=rng.random(F.shape)<.02
            F[perturb]=initial[perturb]
        for it in range(450):
            if left()<80:break
            if it%15==10:p=fine(p,F,lengths)
            val,_,gain=power(p,F,lengths,True)
            if it%40==0:print('controller search',attempt,it,val,left(),flush=True)
            target=gain.argmax(axis=-1)
            delta=gain.max(axis=-1)
            ix=np.flatnonzero(delta.ravel()>1.e-6)
            if not len(ix):break
            order=ix[np.argsort(-delta.ravel()[ix])]
            options=[]
            for number in (len(order),128,32,8,2,1):
                if number>len(order):continue
                use=order[:number]
                new=F.copy();new.ravel()[use]=target.ravel()[use]
                score=power(p,new,lengths)
                if score>val+1.e-7:options.append((score,new))
            if not options:
                for j in order[1:31]:
                    new=F.copy();new.ravel()[j]=target.ravel()[j]
                    score=power(p,new,lengths)
                    if score>val+1.e-7:options.append((score,new))
            if not options:break
            _,F=max(options,key=lambda a:a[0])
        p=fine(p,F,lengths,45);submit(p,F,lengths)
    splits=[0,1,5,20,60,160,360,800,1800,4000,8000,14000,18000,18800,T]
    lengths=[r-l for l,r in zip(splits,splits[1:])]
    F=best[2];p=np.repeat(best[1],len(lengths),axis=0)
    p[0]=static
    for _ in range(3):
        if left()<25:break
        p=fine(p,F,lengths,140);submit(p,F,lengths)


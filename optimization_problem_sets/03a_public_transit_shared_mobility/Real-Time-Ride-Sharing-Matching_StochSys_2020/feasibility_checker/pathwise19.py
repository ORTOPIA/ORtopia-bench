"""P0019 registered large-instance feasibility checks."""

import numpy as np

def physical_step(q,h,ix,start,stop,theta,group,threshold):
    """Advance one type's common unit jump clock between exogenous events."""
    t=start.copy()
    while True:
        rate=theta*q;target=threshold[group,ix];fresh=h+rate*(stop-t);cross=(q>0)&(fresh>=target)
        if not np.any(cross):return q,fresh,ix
        t[cross]+=(target[cross]-h[cross])/rate[cross];h[cross]=target[cross];q[cross]-=1;ix[cross]+=1

def recommend(a,t,j,counts,params):
    # Inputs are restricted to the observed clock, class, public primitives and
    # current counts. The current latent patience and future clocks are unavailable.
    acc=np.sum((a['pickup'][j,:,None]<=a['patience'][None,None,:])*a['patience_probability'],axis=2)
    hold=np.asarray(params[:2]);terminal=max(0.,1.-(t+.5)/len(a['arrival_rate']))
    score=acc*a['weights'][j]-hold[None,:]*terminal/(1+counts)**float(params[2]);score=np.where(counts>0,score,-np.inf)
    choose=np.argmax(score,axis=1);return np.where(np.max(score,axis=1)>0,choose,-1).astype('i1')

def rollout(d,a,params,*,collect=False):
    D,K=d['depth'],d['roots'];q=a['initial_count'].copy();h=np.zeros((K,2));po=np.zeros((K,2),'i2');group=np.arange(K);previous=np.zeros(K);reward=np.zeros(K,'i2');chosen=[];accessible=0;competing=0
    for t in range(D):
        w=K<<t;off=w-K;sl=slice(off,off+w);stop=a['passenger_time'][sl];arrival=a['arrival_time'][sl];j=a['rider'][sl]
        for i in range(2):
            when=arrival[:,i];present=when>=0;mid=np.where(present,when,stop);th=a['poisson_threshold'][:,i,:];theta=a['theta'][i]
            q[:,i],h[:,i],po[:,i]=physical_step(q[:,i].copy(),h[:,i].copy(),po[:,i].copy(),previous,mid,theta,group,th)
            q[:,i]+=present
            q[:,i],h[:,i],po[:,i]=physical_step(q[:,i].copy(),h[:,i].copy(),po[:,i].copy(),mid,stop,theta,group,th)
        decision=recommend(a,t,j,q,params);accessible+=int(np.count_nonzero(q));competing+=int(np.count_nonzero((q>0).all(axis=1)))
        if collect:chosen.append(decision.copy())
        act=np.repeat(decision,2);rr=np.repeat(j,2);left=np.repeat(a['left_patience'][sl],2);left[1::2]=1-left[1::2]
        accepts=(act>=0)&(a['pickup'][rr,np.maximum(0,act)]<=a['patience'][left]);reward=np.repeat(reward,2);reward[accepts]+=a['weights'][rr[accepts],act[accepts]]
        if t+1<D:
            q=np.repeat(q,2,axis=0);q[np.flatnonzero(accepts),act[accepts]]-=1;h=np.repeat(h,2,axis=0);po=np.repeat(po,2,axis=0);previous=np.repeat(stop,2);group=np.repeat(group,2)
    return reward,np.concatenate(chosen) if collect else None,dict(eligible_recommendations=accessible,two_available_driver_types=competing)

def audit_shared_policy(d,a,params,actions,values,batch_size=8192):
    """Independently replay all leaves in batches, using absolute inverse jump times."""
    D,K=d['depth'],d['roots'];N=d['leaf_paths']
    if actions.shape!=(d['decision_nodes'],) or values.shape!=(N,):raise ValueError('Invalid policy or value dimensions')
    for first in range(0,N,batch_size):
        leaves=np.arange(first,min(first+batch_size,N));root=leaves>>D;offs=np.arange(len(leaves));counts=a['initial_count'][root].copy();haz=np.zeros_like(counts,dtype=float);idx=np.zeros_like(counts);prior=np.zeros(len(leaves));pay=np.zeros(len(leaves),'i2')
        for t in range(D):
            choicebit=(leaves>>(D-1-t))&1;node=(K<<t)-K+(leaves>>(D-t));pt=a['passenger_time'][node];cls=a['rider'][node];arrival=a['arrival_time'][node];scores=np.empty((len(node),2))
            for i in range(2):
                table=a['poisson_threshold'][:,i,:];rate=a['theta'][i];inc=arrival[:,i]>=0;mid=np.where(inc,arrival[:,i],pt);cursor=prior.copy()
                for stop,growth in ((mid,inc),(pt,False)):
                    while True:
                        rateq=rate*counts[:,i];threshold=table[root,idx[:,i]];gap=threshold-haz[:,i];wait=np.divide(gap,rateq,out=np.full(len(node),np.inf),where=rateq>0)
                        jump=cursor+wait;before=jump<=stop
                        if not np.any(before):break
                        cursor[before]=jump[before];haz[before,i]=threshold[before];idx[before,i]+=1;counts[before,i]-=1
                    haz[:,i]+=(stop-cursor)*rate*counts[:,i];cursor=stop.copy();counts[:,i]+=growth
                prob=sum(float(prob)*(a['pickup'][cls,i]<=level) for level,prob in zip(a['patience'],a['patience_probability']))
                scores[:,i]=np.where(counts[:,i]>0,prob*a['weights'][cls,i]-params[i]*max(0.,1.-(t+.5)/D)/(1+counts[:,i])**params[2],-np.inf)
            select=np.where(scores[:,1]>scores[:,0],1,0);select=np.where(scores[offs,select]>0,select,-1)
            if not np.array_equal(select,actions[node]):raise ValueError('Saved actions differ from a common admissible policy')
            level=a['patience'][a['left_patience'][node]^choicebit];accept=(select>=0)&(a['pickup'][cls,np.maximum(0,select)]<=level)
            counts[offs[accept],select[accept]]-=1;pay[accept]+=a['weights'][cls[accept],select[accept]];prior=pt
        if not np.array_equal(pay,values[first:first+len(leaves)]):raise ValueError('Common policy leaf payoffs changed')
    return dict(replayed_leaves=N,verified_policy_nodes=len(actions),integer_payoffs=True)

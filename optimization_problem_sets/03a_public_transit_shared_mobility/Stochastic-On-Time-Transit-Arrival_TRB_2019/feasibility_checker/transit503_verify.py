"""P0503 registered large-instance feasibility checks."""

from fractions import Fraction as F
import itertools
import math
import numpy as np

S=2**22

def joint(p,mask,line,t,a):
    """Integrate the winning-wait survival product by inclusion/exclusion."""
    waits=[int(v) for v in a['wait'][p]];others=[i for i in range(len(waits)) if i!=line and mask&(1<<i)]
    end=F(min([waits[line]]+[waits[i] for i in others]));mix=F(int(a['short_numerator'][p,line]),8)
    total=F(0)
    for key,endkey,weight in [('short','short_end',mix),('slow','slow_end',1-mix)]:
        left=int(a[key][p,line]);right=int(a[endkey][p,line])
        b=min(end,max(F(0),t-right));c=min(end,max(F(0),t-left))
        for k in range(len(others)+1):
            for group in itertools.combinations(others,k):
                integral=b**(k+1)/(k+1)
                integral+=((t-left)*(c**(k+1)-b**(k+1))/(k+1)-(c**(k+2)-b**(k+2))/(k+2))/(right-left)
                total+=(-1)**k*weight*integral/(waits[line]*math.prod(waits[i] for i in group))
    return total

def prefix(a,step,policy,suffix,bins,deadline):
    # Return rides go from one of the first four branches to station zero.
    # Each boarding consumes at least one bin. Resolve the cycle in
    # increasing remaining-time order after the acyclic suffix.
    nodes=1+len(a['return_from'])
    values=np.zeros((nodes,bins+1),dtype=np.int64)
    support={int(station):index for index,station in enumerate(a['return_from'])}
    table={}
    for station in range(nodes):
        p=int(a['profile'][station])
        for mask in np.unique(policy[0,station]):
            mask=int(mask)
            parts=[]
            dist={k:[list(map(int,a[k][p]))] for k in ('wait','short_numerator','short','short_end','slow','slow_end')}
            if station in support:
                j=support[station]
                for key,extra in zip(dist,[a['return_wait'][j],8,1,a['return_end'][j],1,a['return_end'][j]]):
                    dist[key][0].append(int(extra))
            dist={k:np.array(v) for k,v in dist.items()}
            for line in range(len(dist['wait'][0])):
                if not mask&(1<<line):continue
                dest=a['outbound'][station,line]
                target=values[dest] if dest<nodes else suffix[dest-nodes]
                horizon=min(bins,math.ceil((dist['wait'][0,line]+dist['slow_end'][0,line])/step))
                exact=[joint(0,mask,line,k*step,dist) for k in range(horizon+1)]
                weights=np.array([int(S*(y-x)) for x,y in zip(exact,exact[1:])],dtype=np.int64)
                parts.append((target,weights))
            table[station,mask]=parts
    for b in range(1,bins+1):
        for station in range(nodes):
            val=0
            for child,w in table[station,int(policy[0,station,b])]:
                n=min(len(w),b)
                val+=int(w[:n]@child[b-n:b][::-1])
            values[station,b]=val//S
    return int(values[0,math.floor(deadline/step)])

def replay_policy(d,a,step,policy):
    step=F(step);T=F(d['deadline_numerator'],d['deadline_denominator']);B=math.ceil(T/step)
    widths=a['widths'];positions=np.r_[0,np.cumsum(widths[:-1])];code=a['profile']
    assert policy.shape==(2,len(code),B+1) and np.all((1<=policy[0])&(policy[0]<=(31 if 'outbound' in a else 15))) and np.all(policy[1]<=15)
    max_bin=min(B,math.ceil((int(a['wait'].max())+int(a['slow_end'].max()))/step));cache={}
    previous=np.full((1,B+1),S,'i8');onboard=np.repeat(previous[:,None,:],4,axis=1);ride={}
    for p in range(d['profiles']):
        for i in range(4):
            mix=F(int(a['short_numerator'][p,i]),8);weights=[]
            for lag in range(1,max_bin+1):
                v=F(0)
                for left,right,wt in [('short','short_end',mix),('slow','slow_end',1-mix)]:
                    l,r=F(int(a[left][p,i])),F(int(a[right][p,i]))
                    v+=wt*max(F(0),min(lag*step,r)-max((lag-1)*step,l))/(r-l)
                coeff=max(0,math.ceil(v*S)-1)
                if coeff:weights.append((lag,coeff))
            ride[p,i]=weights
    returns='outbound' in a and np.any(policy[0]&16)
    for layer in reversed(range(d['legs'])):
        if returns and layer==1:
            return prefix(a,step,policy,previous,B,T)
        sl=slice(positions[layer],positions[layer+1]);nxt=a['successor'][sl];types=code[sl];act=policy[0,sl];stay=policy[1,sl];through=a['through'][sl]
        values=np.zeros((len(types),B+1),'i8');new_onboard=np.zeros((len(types),4,B+1),'i8')
        for p in np.unique(types):
            group=np.flatnonzero(types==p)
            for mask in np.unique(act[group]):
                allowed=np.flatnonzero([mask&(1<<i) for i in range(4)]);key=(int(p),int(mask))
                if key not in cache:
                    coeff={}
                    for i in allowed:
                        v=[joint(p,mask,i,k*step,a) for k in range(max_bin+1)]
                        coeff[int(i)]=[int((y-x)*S) for x,y in zip(v,v[1:])]
                    cache[key]=coeff
                for first in range(0,len(group),128):
                    ids=group[first:first+128];used=act[ids]==mask
                    if not np.any(used):continue
                    tot=np.zeros((len(ids),B+1),'i8')
                    for i in allowed:
                        child=np.where(through[ids,i,None],onboard[nxt[ids,i],i],previous[nxt[ids,i]])
                        for dur,prob in enumerate(cache[key][int(i)],1):
                            if prob:tot[:,dur:]+=prob*child[:,:-dur]
                    values[ids]+=np.where(used,tot//S,0)
            for i in range(4):
                child=np.where(through[group,i,None],onboard[nxt[group,i],i],previous[nxt[group,i]])
                boarded=np.zeros_like(child)
                for lag,coeff in ride[p,i]:boarded[:,lag:]+=coeff*child[:,:-lag]
                new_onboard[group,i]=np.where(stay[group]&(1<<i),boarded//S,values[group])
        previous,onboard=values,new_onboard
    return int(previous[0,math.floor(T/step)])

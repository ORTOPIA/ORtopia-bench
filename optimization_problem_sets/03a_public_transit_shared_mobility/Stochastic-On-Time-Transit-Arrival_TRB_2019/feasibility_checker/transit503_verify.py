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


def _leg_density(arrays, profile, mask, line):
    """Represent a leg density by shifts of t**(k-1)/(k-1)! for t > 0."""
    from collections import defaultdict
    ride = defaultdict(F)
    mix = F(int(arrays['short_numerator'][profile, line]), 8)
    for key, weight in (('short', mix), ('slow', 1-mix)):
        left = int(arrays[key][profile, line])
        right = int(arrays[key + '_end'][profile, line])
        ride[left] += weight / (right-left)
        ride[right] -= weight / (right-left)
    if mask < 0:  # Continue riding without waiting for a new vehicle.
        return {(shift, 1): weight for shift, weight in ride.items() if weight}

    # Density of the arrival that wins a race of uniform waiting times:
    # 1/w_i times the other survival functions, up to the first endpoint.
    waits = list(map(int, arrays['wait'][profile]))
    others = [j for j in range(len(waits)) if j != line and mask & (1 << j)]
    limit = min([waits[line]] + [waits[j] for j in others])
    terms = defaultdict(F)
    for shift, sign in ((0, 1), (limit, -1)):
        poly = [F(sign, waits[line])]
        for j in others:
            after = [F(0)] * (len(poly)+1)
            for power, weight in enumerate(poly):
                after[power] += weight * (waits[j]-shift) / waits[j]
                after[power+1] -= weight / waits[j]
            poly = after
        for power, weight in enumerate(poly):
            for delay, factor in ride.items():
                terms[shift + delay, power + 2] += weight * math.factorial(power) * factor
    return {key: value for key, value in terms.items() if value}


def stationary_probability(d, arrays, policy):
    """Exact continuous-time convolution for a stationary acyclic itinerary.

    If a policy depends on remaining time, permits a return, or its exact
    convolution is too large, retain the independently verified grid bound.
    """
    if np.any(policy[0] & 16) or np.any(policy != policy[:, :, :1]):
        return None
    deadline = F(d['deadline_numerator'], d['deadline_denominator'])
    positions = np.r_[0, np.cumsum(arrays['widths'][:-1])]
    route, layers, kernels = [(0, -1)], [], {}
    for offset in positions[:d['legs']]:
        nxt, actions = {}, []
        for local, onboard in route:
            station = int(offset) + local
            profile = int(arrays['profile'][station])
            mask = int(policy[0, station, 0])
            stay = onboard >= 0 and int(policy[1, station, 0]) & (1 << onboard)
            children = []
            for line in range(4):
                if (line != onboard if stay else not mask & (1 << line)):
                    continue
                destination = int(arrays['successor'][station, line])
                carried = line if arrays['through'][station, line] else -1
                child = nxt.setdefault((destination, carried), len(nxt))
                key = (profile, -1 if stay else mask, line)
                if key not in kernels:
                    kernels[key] = _leg_density(arrays, *key)
                children.append((key, child))
            actions.append(children)
        layers.append(actions)
        route = list(nxt)
    if not route or len(layers) != d['legs'] or any(station for station, _ in route):
        return None

    # Laplace convolution adds both the integer shifts and the orders.
    # Keep a common integer denominator per layer to avoid rational roundoff.
    unit = math.lcm(*(v.denominator for kernel in kernels.values() for v in kernel.values()))
    stride = 1 + len(layers)*max(order for kernel in kernels.values() for _,order in kernel)
    cutoff = (math.floor(deadline) + 1) * stride
    factors = {key: [(t*stride+k, int(v*unit)) for (t,k),v in kernel.items()]
               for key,kernel in kernels.items()}
    suffix = [{0: 1}] * len(route)
    for layer in reversed(layers):
        values, cache, size = [], {}, 0
        for children in layer:
            signature = tuple((key, id(suffix[j])) for key,j in children)
            if signature not in cache:
                poly = {}
                for key,j in children:
                    for edge,weight in factors[key]:
                        for idx,coefficient in suffix[j].items():
                            new = idx + edge
                            if new < cutoff:
                                poly[new] = poly.get(new, 0) + weight*coefficient
                size += len(poly)
                if size > 600000:
                    return None
                cache[signature] = {k:v for k,v in poly.items() if v}
            values.append(cache[signature])
        suffix = values
    result = F(0)
    for idx, coefficient in suffix[0].items():
        t, order = divmod(idx, stride)
        result += coefficient * (deadline-t)**order / math.factorial(order)
    return result / unit**len(layers)

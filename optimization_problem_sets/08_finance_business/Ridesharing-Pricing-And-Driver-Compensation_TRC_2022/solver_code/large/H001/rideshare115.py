"""P0115. Exact finite-horizon fleet, fare and premium-wage MDP in one city."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import json
import os
import signal
import socket
import time

import numpy as np

from core import save, sha


METHOD = 'rideshare_exact_bellman'
PRICES = np.array([240, 280, 330])  # cents per km
WAGES = np.array([130, 165])
ACTIONS = np.array(list(product(range(6), repeat=3)), dtype='int32')
DISCOUNT = Fraction(97, 100)
DEN = 400  # four equally likely outcomes; each discounted continuation weighs 97/400




class Market:
    def __init__(self, d, a):
        self.d, self.a = d, a
        self.fleet = a['fleet']
        self.K, self.Z, self.B = d['fleet_blocks'], d['demand_regimes'], d['reserve_ceiling']
        self.M = len(self.fleet) * self.Z
        self.index = np.full((self.K+1,self.K+1), -1, dtype='int32')
        self.index[self.fleet[:,0], self.fleet[:,1]] = np.arange(len(self.fleet))
        self.demand, self.dist = a['demand'], a['distance']
        self.dp, self.ws = a['price_response'], a['wage_response']

    def blocks(self):
        for start in range(0,self.M,96):
            yield np.arange(start,min(start+96,self.M))

    def offers(self, t, s):
        """For every market and all 216 quotes, return reward, reserve draw, successors."""
        f, z = self.fleet[s//self.Z], s % self.Z
        ids = np.arange(len(s))[:,None]
        reward = np.zeros((len(s),216), dtype='int32')
        premium = np.zeros_like(reward)
        visits = []
        for r in range(3):
            k = np.arange(6)
            demand = self.demand[t,z,r,None] * (100-self.dp[t,z,r,None]*(k//2))
            supply = (f[:,r,None]*self.d['drivers_per_block']) * (100-self.ws[t,z,r,None]*(1-k%2))
            # Integer hundredths of trips matched via a smooth congestion/matching function.
            trips = (demand*supply)//(demand+supply)
            visits.append(trips)
            reward += (trips*(PRICES[k//2]-WAGES[k%2])*self.dist[t,z,r,None])[:,ACTIONS[:,r]]
            premium += (trips*(k%2))[:,ACTIONS[:,r]]
        block = self.d['trips_per_premium_block'] * 100
        debit = (premium+block-1)//block
        # Outcome 0 retains the market. Outcome 1 is solely a demand-regime shock.
        # The two directional rush outcomes relocate occupied vehicle blocks after serving trips.
        same = np.broadcast_to(s[:,None], reward.shape)
        shock = np.broadcast_to((s//self.Z*self.Z+(z+1)%self.Z)[:,None], reward.shape)
        branches = [same, shock]
        for direction in (1,2):
            source = (z+t+direction-1)%3
            dest = (source+direction)%3
            flow = np.zeros_like(reward)
            for r in range(3):
                active = source == r
                if np.any(active):
                    # One driver block relocates per completed block of five trips.
                    trip_scale = 100 * self.d['drivers_per_block'] * 5
                    flow[active] = np.minimum(f[active,r,None],
                        (visits[r][active][:,ACTIONS[:,r]]+trip_scale-1)//trip_scale)
            i = f[:,0,None]+flow*((dest==0).astype(int)-(source==0).astype(int))[:,None]
            j = f[:,1,None]+flow*((dest==1).astype(int)-(source==1).astype(int))[:,None]
            nz = (z+t+direction)%self.Z
            branches.append(self.index[i,j]*self.Z+nz[:,None])
        return reward, debit, branches


def survey(m):
    """Enumerate actual affordable rows and a lower bound on inequivalent observed states."""
    total=0; distinguishable=0; full=0
    low=np.flatnonzero((ACTIONS%2==0).all(axis=1))
    for t in range(m.d['hours']):
        fingerprints=[]
        for s in m.blocks():
            reward,debit,_=m.offers(t,s)
            total+=int(np.maximum(0,m.B+1-debit).sum())
            full+=int((debit.max(axis=1)<=m.B).sum())
            for re,de in zip(reward[:,low],debit):
                # All 27 standard-wage actions cost zero. Distinct payoff fingerprints
                # distinguish markets. Additional distinct affordability masks distinguish reserves.
                thresholds=np.unique(de[de<=m.B])
                fingerprints.append((re.tobytes(),len(thresholds)))
        seen={}
        for key,n in fingerprints:
            seen[key]=max(n,seen.get(key,0))
        distinguishable+=sum(seen.values())
    return dict(value_states=m.M*(m.B+1)*m.d['hours'],affordable_action_rows=total,
                distinct_clock_states_by_immediate_payoff_or_affordability=distinguishable,
                market_hours_with_complete_216_menu_at_highest_reserve=full)


def structure(d,a):
    return dict(full_grid=bool(len(np.unique(ACTIONS,axis=0))==216),positive_initial_support=bool(np.all(a['initial']>0)),
                all_fleet_compositions_present=bool(len(np.unique(a['fleet'],axis=0))==(d['fleet_blocks']+1)*(d['fleet_blocks']+2)//2 and np.all(a['fleet']>=0) and np.all(a['fleet'].sum(axis=1)==d['fleet_blocks'])),
                four_equiprobable_outcomes=d['transition_weights']==[1]*4,zero_terminal=d['terminal_reward']==0,
                exact_discount=d['discount']==[97,100],no_policy_or_value_in_input=set(a)=={'fleet','demand','distance','price_response','wage_response','initial'})


def backwards(m,t,future,den,stored=None):
    H=m.d['hours'];shape=(m.M,m.B+1)
    bound=reward_upper(m)*H*den
    dtype='int64' if bound<2**62 else object
    values=np.empty(shape,dtype=dtype);actions=np.empty(shape,dtype='uint8');rows=0
    if future is not None:future=future.astype(dtype,copy=False)
    for s in m.blocks():
        reward,debit,to=m.offers(t,s)
        base=reward.astype(dtype)*den
        ids=np.arange(len(s))
        for b in range(m.B+1):
            valid=debit<=b;rows+=int(valid.sum())
            if future is None:q=base.copy()
            else:
                rest=np.maximum(0,b-debit)
                q=base+97*(future[to[0],rest]+future[to[1],rest]+future[to[2],rest]+future[to[3],rest])
            q[~valid]=-1
            if stored is None:
                policy=q.argmax(axis=1);val=q[ids,policy]
            else:
                policy=stored[0][s,b].astype(int)
                if np.any(policy>=216):raise ValueError('Unknown action')
                val=stored[1][s,b]
                if np.any(q[ids,policy]!=val) or np.any(q.max(axis=1)!=val):raise ValueError('Bellman inequality or policy equality failed')
            values[s,b]=val;actions[s,b]=policy
    return values,actions,rows


def reward_upper(m):
    return int(m.K*m.d['drivers_per_block']*100*(max(PRICES)-min(WAGES))*int(m.dist.max()))


def store_layer(root,t,actions,values):
    path=root/('layer-%02d.npz'%t);temp=path.with_suffix('.pending')
    if any(int(v).bit_length()>127 for v in (values.max(),values.min())):raise ValueError('128-bit archive overflow')
    with temp.open('wb') as out:
        np.savez_compressed(out,action=actions,value=values.astype('S40'))
    temp.replace(path)


def load_layer(root,t):
    with np.load(root/('layer-%02d.npz'%t),allow_pickle=False) as arc:
        a=arc['action'];v=arc['value']
        return a,np.fromiter(map(int,v.ravel()),dtype=object,count=v.size).reshape(v.shape)


def backward_search(root,m):
    future=None;den=1
    for t in reversed(range(m.d['hours'])):
        future,policy,_=backwards(m,t,future,den)
        store_layer(root,t,policy,future);den*=DEN


def forward(m,policies):
    """Integer occupation propagation independent of the backward values."""
    mass=np.asarray(m.a['initial'],dtype='int64').copy()
    initial=int(mass.sum());total=Fraction();B=m.B
    for t,policy in enumerate(policies):
        nxt=np.zeros_like(mass);gain=0
        for s in m.blocks():
            reward,debit,to=m.offers(t,s)
            rows=np.arange(len(s))[:,None]
            act=policy[s].astype(int)
            remain=np.arange(B+1)[None,:]-debit[rows,act]
            if remain.min()<0:raise ValueError('Policy overdraws shared reserve')
            # Blocked dot products can exceed 64-bit towards the horizon.
            gain+=sum(int(w)*int(r) for w,r in zip(mass[s].ravel(),reward[rows,act].ravel()))
            if t+1<len(policies):
                for branch in to:np.add.at(nxt,(branch[rows,act],remain),mass[s])
        total+=DISCOUNT**t*Fraction(gain,initial*4**t)
        if t+1<len(policies) and int(nxt.sum())!=initial*4**(t+1):raise ValueError('Lost probability mass')
        mass=nxt
    return total


def pair(f):
    return [str(f.numerator),str(f.denominator)]


def check_certificate(root,d,a):
    m=Market(d,a);H=d['hours'];future=None;den=1;rows=0
    policies=np.zeros((H,m.M,m.B+1),dtype='uint8');first=H
    for t in reversed(range(H)):
        if not (root/('layer-%02d.npz'%t)).exists():break
        action,values=load_layer(root,t)
        if action.shape!=policies[t].shape or values.shape!=action.shape:raise ValueError('Layer shape mismatch')
        _,_,count=backwards(m,t,future,den,(action,values));rows+=count
        policies[t]=action;future=values;den*=DEN;first=t
    lower=forward(m,policies)
    if first==0:
        initial=a['initial']
        upper=Fraction(sum(int(w)*int(v) for w,v in zip(initial.ravel(),future.ravel())),
                       int(initial.sum())*DEN**(H-1))
        if upper!=lower:raise ValueError('Exact forward and backward objectives differ')
    else:
        upper=sum((DISCOUNT**t*reward_upper(m) for t in range(first)),Fraction())
        if future is not None:upper+=DISCOUNT**first*Fraction(int(future.max()),DEN**(H-1-first))
    if lower>upper:raise ValueError('Invalid bounds')
    np.savez_compressed(root/'solution.npz',action=policies)
    return dict(passed=True,global_optimum_proved=lower==upper,first_proved_layer=first,
                checked_bellman_rows=rows,terminal_value=0,discount=[97,100],
                exact_lower=pair(lower),exact_upper=pair(upper),exact_forward_return=pair(lower),
                objective=float(lower),lower_bound=float(lower),upper_bound=float(upper),
                objective_unit=d['monetary_unit'])



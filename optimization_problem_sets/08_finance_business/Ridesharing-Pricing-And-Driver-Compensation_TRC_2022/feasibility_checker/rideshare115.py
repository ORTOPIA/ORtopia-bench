"""P0115 registered large-instance feasibility checks."""

from fractions import Fraction
from itertools import product
import numpy as np

PRICES = np.array([240, 280, 330])

WAGES = np.array([130, 165])

ACTIONS = np.array(list(product(range(6), repeat=3)), dtype='int32')

DISCOUNT = Fraction(97, 100)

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

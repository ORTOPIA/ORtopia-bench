"""Price the common fuel constraint while optimizing the original ramped commitment path."""
import math
import numpy as np
from numba import njit


def dispatch_grid(p, init, bp):
    low, high, ramp = p["C_lower"], p["C_upper"], p["V_ramp"]
    anchors = [low, high, p["V_startup_shutdown"], init["initial_generation"], *bp]
    # At a priced optimum every connected run of tight ramp equalities can be
    # shifted to a breakpoint, initial condition or a binding operating bound.
    # Every output in that run is its anchored value plus an integer times r.
    grid = sorted({round(a + k*ramp, 11) for a in anchors
                   for k in range(math.floor((low-a)/ramp)-1,math.ceil((high-a)/ramp)+2)
                   if low-1e-10 <= a+k*ramp <= high+1e-10})
    return np.array(grid)


@njit(cache=True)
def price_path(grid, cost, idle, revenue, lower_neighbors, upper_neighbors, startup_power,
               seg, frac, start_state, su, sd, price, record):
    n, k = len(idle), len(grid)
    # 0 is established off, 1 is newly off. States 2+j and 2+k+j are
    # established on and newly started, respectively, at output grid[j].
    states = 2+2*k
    prev = np.full(states,np.inf)
    prev_fuel = np.zeros(states)
    curr = np.empty(states)
    curr_fuel = np.empty(states)
    prev[start_state]=0.
    back = np.zeros((n if record else 1, states), np.int16)
    path = np.zeros(n if record else 0,np.int16)
    candidates=np.empty(k,np.int32)
    best_on=np.empty(k,np.int32)
    for t in range(n):
        row=t if record else 0
        curr[:]=np.inf
        # A newly shut unit needs this second off period; a mature one may wait.
        off=0 if prev[0]<=prev[1] else 1
        curr[0]=prev[off]
        curr_fuel[0]=prev_fuel[off]
        if record:back[row,0]=off
        shut=2
        for j in range(k):
            j0=2+j
            if startup_power[j] and prev[j0]<prev[shut]:shut=j0
            best_on[j]=j0 if prev[j0]<=prev[j0+k] else j0+k
        if startup_power[shut-2]:
            curr[1]=prev[shut]+sd+cost[t,0]
            curr_fuel[1]=prev_fuel[shut]
            if record:back[row,1]=shut
        curr[0]+=cost[t,0]
        # The cheapest predecessor in the moving ramp window, in O(k) per period.
        head=tail=right=0
        for j in range(k):
            while head<tail and candidates[head]<lower_neighbors[j]:head+=1
            while right<upper_neighbors[j]:
                while head<tail and prev[best_on[candidates[tail-1]]]>=prev[best_on[right]]:tail-=1
                candidates[tail]=right
                tail+=1
                right+=1
            previous=best_on[candidates[head]]
            value=idle[t]+(price-revenue[t])*grid[j]+cost[t,seg[j]]+frac[j]*(cost[t,seg[j]+1]-cost[t,seg[j]])
            slot=2+j
            curr[slot]=prev[previous]+value
            curr_fuel[slot]=prev_fuel[previous]+grid[j]
            if record:back[row,slot]=previous
            if startup_power[j]:
                curr[slot+k]=prev[0]+su+value
                curr_fuel[slot+k]=prev_fuel[0]+grid[j]
                if record:back[row,slot+k]=0
        prev,curr=curr,prev
        prev_fuel,curr_fuel=curr_fuel,prev_fuel
    state=np.argmin(prev)
    value, fuel=prev[state],prev_fuel[state]
    if record:
        for t in range(n-1,-1,-1):
            path[t]=state
            state=back[t,state]
    return value,fuel,path


class PricedCommitment:
    def __init__(self,data,components,prepared=None):
        self.components=components
        n,p,init,bp,cost,idle,revenue=prepared if prepared is not None else components['commitment_data'](data)
        self.n=n
        self.p=p
        self.init=init
        self.bp=bp
        self.cost=cost
        self.idle=idle
        self.revenue=revenue
        self.grid=dispatch_grid(p,init,bp)
        self.seg=np.clip(np.searchsorted(bp,self.grid,'right')-1,0,len(bp)-2)
        self.frac=(self.grid-bp[self.seg])/(bp[self.seg+1]-bp[self.seg])
        self.left=np.searchsorted(self.grid,self.grid-p['V_ramp']-1e-9)
        self.right=np.searchsorted(self.grid,self.grid+p['V_ramp']+1e-9,'right')
        self.startup_power=self.grid<=p['V_startup_shutdown']+1e-9
        self.start=0
        if init['initial_on']:
            j=np.argmin(np.abs(self.grid-init['initial_generation']))
            assert abs(self.grid[j]-init['initial_generation'])<1e-8
            self.start=2+j

    def evaluate(self,price,record=False):
        value,fuel,path=price_path(self.grid,self.cost,self.idle,self.revenue,self.left,self.right,
                            self.startup_power,self.seg,self.frac,self.start,self.p['startup_cost'],
                            self.p['shutdown_cost'],price,record)
        return dict(price=price, penalized=value, fuel=fuel,
                    lower_bound=value-price*self.p['fuel_supply_Q'],path=path)

    def decode(self,row):
        state=row['path']
        y=(state>=2).astype(float)
        x=np.zeros(len(y))
        x[state>=2]=self.grid[(state[state>=2]-2)%len(self.grid)]
        prev=np.r_[self.init['initial_on'],y[:-1]]
        u=(y>prev).astype(float)
        f=self.components['interpolate_cost'](self.bp,self.cost,x)
        obj=float(f.sum()+self.idle@y+self.p['startup_cost']*u.sum()+self.p['shutdown_cost']*(prev-y+u).sum()-self.revenue@x)
        return np.vstack((y,u,x,f)),obj

    def solve(self,max_evals=30):
        raw_budget=self.p['fuel_supply_Q']
        budget=raw_budget-max(1.e-8,3.e-10*abs(raw_budget))
        low=self.evaluate(0.)
        if low['fuel']<=budget:
            latest=self.evaluate(0.,True)
            vec,upper=self.decode(latest)
            return 0.,latest['lower_bound'],upper,vec,2
        hi_price=max(1.,float(np.max(self.revenue)))+5.
        hi=self.evaluate(hi_price)
        if hi['fuel']>budget:raise ValueError('Priced fuel did not bracket the input budget')
        calls=2
        for _ in range(max_evals-4):
            diff=low['fuel']-hi['fuel']
            if diff<=1e-8:break
            # Intersect the two supporting lines of the concave fuel-dual function.
            m=(hi['penalized']-hi['price']*hi['fuel']-low['penalized']+low['price']*low['fuel'])/diff
            if min(m-low['price'],hi['price']-m)<=2e-12*(1+abs(m)):break
            v=self.evaluate(m)
            calls+=1
            if v['fuel']>budget:low=v
            else:hi=v
        high_fuel=self.evaluate(low['price'],True)
        low_fuel=self.evaluate(hi['price'],True)
        vec,upper=self.decode(low_fuel)
        other,_=self.decode(high_fuel)
        if np.array_equal(vec[0],other[0]) and high_fuel['fuel']>low_fuel['fuel']:
            # A convex combination at fixed on/off states preserves every ramp and
            # pointwise bound. Evaluate the original PWL costs on the mixed output.
            weight=np.clip((budget*(1-3e-13)-vec[2].sum())/(other[2].sum()-vec[2].sum()),0.,1.)
            x=vec[2]+weight*(other[2]-vec[2])
            f=self.components['interpolate_cost'](self.bp,self.cost,x)
            mix=upper+float(np.sum(f-vec[3])-self.revenue@(x-vec[2]))
            if mix<upper:vec[2]=x;vec[3]=f;upper=mix
        best=max((low,hi),key=lambda r:r['lower_bound'])
        return best['price'],best['lower_bound'],upper,vec,calls+2

    def conservative_slack(self,price):
        # A path adds at most n stage costs. Bound floating addition error using
        # the total absolute scale along any path and the 11-decimal grid error.
        high=self.p['C_upper']
        absolute=float(np.sum(np.max(np.abs(self.cost),axis=1)+high*(np.abs(self.revenue)+abs(price))
                                  +np.abs(self.idle)+self.p['startup_cost']+self.p['shutdown_cost']+1.))
        slopes=np.max(np.abs(np.diff(self.cost,axis=1)/np.diff(self.bp)),axis=1)
        grid_allowance=1e-10*float(np.sum(slopes+np.abs(self.revenue)+abs(price)+1.))
        return 32*(self.n+8)*np.finfo(float).eps*(absolute+abs(price*self.p['fuel_supply_Q']))+grid_allowance

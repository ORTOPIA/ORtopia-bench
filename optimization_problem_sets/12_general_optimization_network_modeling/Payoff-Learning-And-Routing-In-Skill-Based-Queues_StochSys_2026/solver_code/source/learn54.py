"""Adaptive FCFS policy for the original policy optimization. The environment alone owns theta."""
import math
import numpy as np


class Learner:
    def __init__(self, arrivals, capacities, actions):
        self.arrivals=np.asarray(arrivals)
        self.n=len(arrivals)
        self.actions=np.asarray(actions)
        self.best=0
        self.counts=[0]*(self.n*self.n)
        self.sums=[0]*len(self.counts)
        self.prefix=[{} for _ in self.counts]
        self.next_level=[1]*len(self.counts)
        self.level=0
        self.exploratory=np.asarray(capacities)/sum(capacities)

    def observe(self, line, reward):
        self.counts[line]+=1
        self.sums[line]+=int(reward)
        k=self.next_level[line]
        if self.counts[line]!=k**4:
            return
        self.prefix[line][k]=self.sums[line]
        self.next_level[line]+=1
        if min(self.next_level)<=self.level+1:
            return
        self.level+=1
        k=self.level
        totals=[p.pop(k) for p in self.prefix]
        # Scores have common denominator k^4. Tolerance Lambda/k translates
        # into the integer comparison below. Object arithmetic avoids overflow.
        scores=self.actions.astype(object)@np.asarray(totals,dtype=object)
        threshold=max(scores)-int(sum(self.arrivals))*k**3
        self.best=next(h for h,v in enumerate(scores) if v>=threshold)

    def route(self, i, t, rng):
        # g is exactly 1/(1+t) in the mathematical policy, with infinite integral.
        if rng.random()<1/(1+t):
            probabilities=self.exploratory
        else:
            probabilities=self.actions[self.best,i*self.n:(i+1)*self.n]/self.arrivals[i]
        u=rng.random()
        total=0
        for j,p in enumerate(probabilities):
            total+=p
            if u<total: return j
        return len(probabilities)-1


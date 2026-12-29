"""Upper bound for P0498 H001 using the registered evaluator's private input.

An offer that can win at any admissible parameter and covariance cannot be
eliminated.  Find witnesses on a lattice inside the radius-two ball with
Lambda = 2**60 I. The public unit feature-norm bound makes the score bonus
at most 2**(-31), or 512 ticks on the 256 * 2**32 grid. We retain only
strict wins proved by integer comparisons of enclosed logistic scores.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from numba import njit

from branch498 import KEYS, ENDS

sys.path.insert(0,str(Path(__file__).resolve().parents[3]/"feasibility_checker"))
from private498_math import logistic, replay_sigmoid


@njit
def forced_sum(prices, features, revenues, theta, sigmoid):
    total=0
    for t in range(len(prices)):
        # The highest price wins at the admissible zero parameter.
        best=revenues[t,6]
        minimum=revenues[t,:].min()
        for h in range(len(theta)):
            if minimum>=best:
                break
            winner=-1
            lead=-1
            other=-1
            current=-1
            for j in range(7):
                z=2048
                for k in range(4):
                    z+=features[t,j,k]*theta[h,k]
                lo=prices[t,j]*sigmoid[z,0]
                hi=prices[t,j]*sigmoid[z,1]
                if lo>lead:
                    other=max(current,other)
                    winner=j
                    current=hi
                    lead=lo
                else:
                    other=max(hi,other)
            if lead>other+512:
                best=min(best,revenues[t,winner])
        total+=best
    return total


def upper_bound(instance):
    d=json.loads(instance.read_bytes())
    T=d["periods"]
    pilot=d["exploration_periods"]
    if (T,pilot,d["gamma"],d["ridge"],d["theta_scale"],d["feature_scale"]) != (1012041,4096,"1/2",400,64,64):
        raise ValueError("Expected the registered P0498 H001 pricing model")
    private=np.array(d["unknown_theta_ticks"],dtype=np.int64)
    if private.shape!=(4,) or sum(int(v)**2 for v in private)>4096:
        raise ValueError("Private parameter is outside the unit ball")
    grid=1<<32
    demand=np.array([logistic(i,17)[1] for i in range(-4096,4097)],dtype=np.int64)
    sigmoid=np.array([replay_sigmoid(i,1024) for i in range(-2048,2049)],dtype=np.int64)
    directions=np.random.default_rng(517).standard_normal((256,4))
    unit=np.eye(4,dtype=np.int64)*32
    theta=np.trunc(32*directions/np.linalg.norm(directions,axis=1)[:,None]).astype(np.int64)
    theta=np.vstack(([0,0,0,0],unit,-unit,theta))
    if (theta*theta).sum(axis=1).max()>1024:
        raise ValueError("Inadmissible witness parameter")
    with np.load(instance.with_name("data.npz"),allow_pickle=False) as data:
        columns=[data[k].astype(np.int64) for k in KEYS]
    if any(x.shape!=(T,) for x in columns):
        raise ValueError("Wrong number of customer contexts")
    exploration=adaptive=0
    for start in range(0,T,70000):
        end=min(start+70000,T)
        n=end-start
        s,k,b,x,y,z,w=(a[start:end] for a in columns)
        prices=np.zeros((n,7),dtype=np.int64)
        features=np.empty((n,7,4),dtype=np.int64)
        for j,tick in enumerate(ENDS):
            prices[:,j]=tick+(s if j<6 else 0)
            features[:,j,0]=np.clip(38+b-3*j-w*np.maximum(0,j-k+1),-49,49)
            features[:,j,1]=x+2*(j-3)
            features[:,j,2]=y+(j*j+1)%7-3
            features[:,j,3]=z+(2*j+1)%5-2
        if (features**2).sum(axis=2).max()>4096 or np.diff(prices,axis=1).min()<1 or prices.min()<=0:
            raise ValueError("Inconsistent feature or price domain")
        means=demand[features@private+4096]
        cut=max(0,min(n,pilot-start))
        weights=np.diff(prices[:cut]**2,prepend=0,axis=1)
        exploration+=int((weights*means[:cut]).sum())
        revenues=prices[cut:]*means[cut:]
        adaptive+=int(forced_sum(prices[cut:],features[cut:],revenues,theta,sigmoid))
    return Fraction(exploration+512*adaptive,2*256*256*grid)


if __name__=="__main__":
    # Round outward to the next increment of 1e-8.
    certificate=upper_bound(Path(sys.argv[1]))
    scale=10**8
    ticks=-((-certificate.numerator*scale)//certificate.denominator)
    print(f"{ticks//scale}.{ticks%scale:08d}")

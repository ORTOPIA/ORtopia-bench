"""Find admissible exclusion certificates using only public contexts.

Each accepted removal can only raise the minimum revenue of the residual
set, for every possible private parameter. No fitted parameter or revenue
tape is needed to search for covers independently across customers.
"""
import base64
import io
import math
from pathlib import Path

import numpy as np
from numba import njit

KEYS = ('shift','switch','bias','x1','x2','x3','sensitivity')
ENDS = (88,130,160,185,212,235,256)


@njit
def covered(i, prices, v, root, depth, stack):
    # Project the radius-two parameter ball onto v_i. In each slab use a
    # lower estimate of the rival index obtained from the Gram determinant.
    # The independent verifier uses integer arithmetic and Taylor enclosures.
    norm = 0
    for k in range(4):
        norm += v[i,k]**2
    if not norm:
        return False
    size = 1 << max(10,depth+1)
    unit = 1 << 32
    stack[0,0] = -2*size
    stack[0,1] = 2*size
    stack[0,2] = depth
    top = 1
    while top:
        top -= 1
        left,right,budget = stack[top]
        near = max(0,left,-right)
        residual = norm*(size//32)**2-near**2
        if residual < 0:
            continue
        # Two extra integer units ensure a conservative search margin.
        high = prices[i]*(math.ceil(unit/(1+math.exp(-right/size)))+2)
        wins = False
        for j in range(6,-1,-1):
            if i == j:
                continue
            if j < i and (256*unit-high)*root <= 2*unit*math.sqrt(norm):
                continue
            dot = 0
            other = 0
            for k in range(4):
                dot += v[i,k]*v[j,k]
                other += v[j,k]**2
            dist = norm+other-2*dot
            gram = norm*other-dot*dot
            sq = gram*residual
            radius = int(math.sqrt(sq))
            if radius*radius < sq:
                radius += 1
            edge = right if dot < 0 else left
            z = max(-2*size,(dot*edge-radius)//norm)
            low = prices[j]*(math.floor(unit/(1+math.exp(-z/size)))-2)
            if (low-high)*root > 2*unit*math.sqrt(dist):
                wins = True
                break
        if not wins:
            if not budget:
                return False
            mid = (left+right)//2
            stack[top,0],stack[top,1],stack[top,2] = left,mid,budget-1
            stack[top+1,0],stack[top+1,1],stack[top+1,2] = mid,right,budget-1
            top += 2
    return True


@njit
def search(rows,root):
    prices = np.empty(7,dtype=np.int64)
    v = np.empty((7,4),dtype=np.int64)
    stack = np.empty((21,3),dtype=np.int64)
    depth = np.zeros((6,rows.shape[0]),dtype=np.uint8)
    for t in range(len(rows)):
        shift,switch,bias,x,y,z,w = rows[t]
        for j in range(7):
            prices[j] = ENDS[j]+(shift if j<6 else 0)
            v[j,0] = max(-49,min(49,38+bias-3*j-w*max(0,j-switch+1)))
            v[j,1] = x+2*(j-3)
            v[j,2] = y+(j*j+1)%7-3
            v[j,3] = z+(2*j+1)%5-2
        for i in range(6):
            eligible = True
            for j in range(i+1,7):
                diff = 0
                for k in range(4):
                    diff += (v[j,k]-v[i,k])**2
                if (128*root*(prices[j]-prices[i]))**2 > 81*(prices[i]*root+256)**2*diff:
                    eligible = False
                    break
            if eligible and covered(i,prices,v,root,17,stack):
                depth[i,t] = 17
    return depth


def solve(instance,d):
    if d['case'] != 'H001' or d['ridge'] != 400 or d['gamma'] != '1/2':
        raise ValueError('Expected P0498 large H001')
    with np.load(Path(instance).with_name('data.npz'),allow_pickle=False) as data:
        rows = np.column_stack([data[k][d['exploration_periods']:] for k in KEYS]).astype(np.int64)
    decisions = search(rows,math.isqrt(d['ridge']))
    archive = io.BytesIO()
    np.savez_compressed(archive,**{f'depth_{i}':x for i,x in enumerate(decisions)})
    return {'npz_base64':base64.b64encode(archive.getvalue()).decode('ascii')}

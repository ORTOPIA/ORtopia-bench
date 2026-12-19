import hashlib

from fractions import Fraction as F

from itertools import product

import numpy as np

import scipy.sparse as sp

from sympy import Matrix


def day_formulation(d, a):
    n = d['n']; cap = d['truck_capacity']; q = d['fleet']
    I = sp.eye(n,format='csr',dtype=np.int8)
    zero = sp.csr_matrix((n,n),dtype=np.int8)
    head = sp.csr_matrix((n,1),dtype=np.int8)
    row = sp.csr_matrix(np.ones((1,n),dtype=np.int8))
    empty = sp.csr_matrix((1,n),dtype=np.int8)
    mat = sp.bmat([[sp.csr_matrix([[1]]),row,empty],[head,I,zero],[head,I,-cap*I],
                   [sp.csr_matrix((1,1)),empty,row]],format='csr',dtype=np.int8)
    rhs = np.r_[d['initial_supplier'],a['inventory_capacity']-a['initial_stock'],
                np.zeros(n,dtype=int),q]
    fees = d['fixed_cost']*n+a['distance_numerator'].astype(np.int64)
    # A linear lookahead values each delivered unit at the avoided shortage penalty.
    # At the initial state each customer can receive exactly one full truck.
    # The binary choice of the q least expensive sites is exact for this proxy.
    assigned = np.zeros(n,dtype=np.int64); assigned[:q] = 1
    loads = cap*assigned
    sale = int(d['initial_supplier']-loads.sum())
    decision = np.r_[sale,loads,assigned]
    lhs = mat@decision
    assert np.all(lhs<=rhs) and (rhs==lhs).sum()>=n and min(decision)>=0
    assert mat.shape==(2*n+2,2*n+1) and np.all(1+np.diff(fees)>1)
    assert fees[-1]<n*cap*(d['loss_penalty']-d['external_price'])
    value = F(int(fees[:q].sum()),n)-sale*d['external_price']-int(loads.sum())*d['loss_penalty']
    return dict(rows=mat.shape[0], columns=mat.shape[1], integer_columns=n, nonzeros=mat.nnz,
                objective=str(value),method='full physical sparse rows + sorted integral dispatch optimizer',
                witness=dict(full_trucks_to_first=q,supplier_external_sale=sale),claim='one_day_linear_lookahead_optimal')

def original_lower(d,a):
    n=d['n']; cap=d['truck_capacity']; rho=d['external_price']; penalty=d['loss_penalty']
    mean8=a['low_demand'].astype(np.int64)*a['p_low_eighths']+a['high_demand'].astype(np.int64)*(8-a['p_low_eighths'])
    fees = n*d['fixed_cost']+a['distance_numerator'].astype(np.int64)
    supply=d['supply']; mass=d['supply_quarters']; maximum=d['supplier_capacity']
    e_supply=F(sum(x*p for x,p in zip(supply,mass)),4)
    e_available=F(sum(min(x,maximum)*p for x,p in zip(supply,mass)),4)
    filled8=min(d['fleet']*cap*8,e_available*8)
    assert F(filled8).denominator==1 and np.all(mean8<=8*a['inventory_capacity'])
    cum=mean8.cumsum(); amounts=np.maximum(0,np.minimum(mean8,int(filled8)-cum+mean8))
    marginal=fees+(rho-penalty)*cap*n
    assert np.all(marginal<0) and np.all(np.diff(marginal)>0)
    lower=penalty*F(int(mean8.sum()),8)-rho*e_supply+d['holding_supplier']*e_available
    return lower+F(int(marginal@amounts),8*n*cap), -rho*e_supply+d['holding_supplier']*e_available

def groups(d,a):
    n=d['n']; rank=np.arange(n,dtype=np.int64)
    scarce=(d['supply'][0]//d['truck_capacity'])
    # In phase p visit sites p,p+3,... . In a low-supply day only the first scarce are eligible.
    certain=(rank//3<scarce).astype(np.int64)
    codes=((((a['inventory_capacity'].astype(np.int64)*4+a['low_demand'])*8+a['high_demand'])*8+
            a['p_low_eighths'])*2+certain)
    count=np.bincount(codes)
    fee_total=np.zeros(len(count),dtype=np.int64)
    np.add.at(fee_total,codes,n*d['fixed_cost']+a['distance_numerator'])
    for k in np.flatnonzero(count):
        z=int(k)
        y, always=divmod(z,2); y, p=divmod(y,8); y, high=divmod(y,8); u, low=divmod(y,4)
        yield (u,low,high,p,bool(always)), int(count[k]),int(fee_total[k])

def cycle(key,d):
    u,lo,hi,p,always=key
    denominator=4*8**3
    matrix=[]; rhs=[]
    for x in range(u+1):
        transitions=[0]*(u+1);cost=0;trips=0
        for available,wm in ((True,4 if always else 3),(False,0 if always else 1)):
            if not wm:continue
            delivery=min(d['truck_capacity'],u-x) if available else 0
            for path in product((0,1),repeat=3):
                stock=x+delivery; w=wm; charge=d['external_price']*delivery
                for bit in path:
                    shock=hi if bit else lo; w*=8-p if bit else p
                    charge+=d['loss_penalty']*max(0,shock-stock)
                    stock=max(0,stock-shock)
                    charge+=d['holding_customer']*stock
                transitions[stock]+=w;cost+=w*charge;trips+=w*int(delivery>0)
        assert sum(transitions)==denominator
        matrix.append([denominator]+[denominator*(j==x)-transitions[j] for j in range(1,u+1)])
        rhs.append([cost,trips])
    solution=Matrix(matrix).inv()*Matrix(rhs)
    return dict(type=list(key), average_cycle=[str(x) for x in solution[0,:]],
                potentials=[['0','0']]+[[str(x) for x in solution[j,:]] for j in range(1,u+1)])

def solve(d, folder):
    path=folder/d['columns']
    if hashlib.sha256(path.read_bytes()).hexdigest()!=d['column_sha256']: raise ValueError('station columns changed')
    with np.load(path) as archive:
        a={k:archive[k] for k in archive}
    stage=day_formulation(d,a)
    lower,supplier=original_lower(d,a)
    policy=supplier; certificates=[]
    for key,count,total_fee_numerator in groups(d,a):
        cert=cycle(key,d)
        holding,trips=map(F,cert['average_cycle'])
        policy+=(count*holding+F(total_fee_numerator,d['n'])*trips)/3
        certificates.append(cert)
    assert lower<=policy
    return dict(id=d['id'],column_sha256=d['column_sha256'],daily_original_action_set=stage,
                bounds_scope='infinite_horizon_original',optimality='global_enclosure',lower_exact=str(lower),
                upper_exact=str(policy),lower=float(lower),upper=float(policy),marginal_certificates=certificates,
                policy='Cycle station ranks by residue modulo 3. Send at most one truck with a capacity-capped top-up to the first floor(x0/C) eligible stations up to fleet size. Sell remaining supplier inventory.')

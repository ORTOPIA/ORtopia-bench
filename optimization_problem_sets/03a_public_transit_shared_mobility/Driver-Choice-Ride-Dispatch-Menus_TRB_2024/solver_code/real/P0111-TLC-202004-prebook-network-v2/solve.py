"""Offline menu optimization. Requires NumPy and Numba. Single-threaded."""
import os
for env in ('NUMBA_NUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[env]='1'
import numpy as np
from numba import njit
from fractions import Fraction as F
import math

@njit
def sweep(order,off,col,U,menu,none,load,perturb):
    # Given all other menus, a driver's gain is a fractional knapsack over
    # at most four orders. Dinkelbach updates require only the four largest
    # positive marginal coefficients, excluding saturated orders.
    changed=0
    values=np.zeros(4)
    winners=np.zeros(4,np.int64)
    for i in order:
        denom=1.
        for a in menu[i]:
            if a>=0:denom+=U[a]
        old=0.
        for a in menu[i]:
            if a>=0:
                j=col[a]
                none[j]/=(1-U[a]/denom)
                load[j]-=1
                old+=U[a]*none[j]/denom
        ratio=0.
        if not perturb:
            ratio=old
            for k in range(20):
                values[:]=0.
                winners[:]=-1
                for a in range(off[i],off[i+1]):
                    j=col[a]
                    if load[j]>=5:continue
                    gain=U[a]*(none[j]-ratio)
                    if gain<=values[3]:continue
                    q=3
                    while q>0 and gain>values[q-1]:
                        values[q]=values[q-1];winners[q]=winners[q-1];q-=1
                    winners[q]=a
                    values[q]=gain
                n=0.;z=1.
                for a in winners:
                    if a>=0:
                        z+=U[a];n+=U[a]*none[col[a]]
                nxt=n/z
                if nxt<=ratio+1e-13:break
                ratio=nxt
            if nxt>old+1.e-12:
                menu[i,:]=winners
                changed+=1
        else:
            menu[i,:]=-1
        D=1.
        for a in menu[i]:
            if a>=0:D+=U[a]
        for a in menu[i]:
            if a>=0:
                j=col[a]
                none[j]*=1-U[a]/D
                load[j]+=1
    return changed

def optimize(d):
    drivers=d['drivers'];orders=d['orders'];m=len(orders);n=len(drivers)
    bucket=[[] for _ in range(len(d['slots'])+14)]
    for j,(y,t,o,z)in enumerate(orders):bucket[y].append(j)
    arc=[bucket[w]+bucket[w+1]+bucket[w+14]for w in range(len(d['slots']))]
    off=np.zeros(n+1,np.int64)
    for i,r in enumerate(drivers):off[i+1]=off[i]+len(arc[r[0]])
    cols=np.empty(off[-1],np.int32)
    U=np.empty(off[-1])
    wt=[[float(F(x))for x in pair]for pair in d['weights']]
    ub=0.
    for i,(w,l,k,t0,v,g)in enumerate(drivers):
        Q=d['route_medians'][w//14]
        ids=arc[w];sl=slice(off[i],off[i+1]);cols[sl]=ids
        U[sl]=[wt[k][int(o!=z)]/(1+(0 if l==o else d['travel_seconds'][l])/600)/
               (1+abs(3600*((y-w)%14)+t-t0)/10800)/(1+abs(v-Q[o*2+z])/(1800+v))*
               (1+.2*(z==g))*(1-.2*(y==w+14))for j in ids for y,t,o,z in (orders[j],)]
        high=np.partition(U[sl],-4)[-4:].sum()
        ub+=high/(1+high)
    rng=np.random.default_rng(317)
    best=-1;trace=[]
    for seed in range(3):
        X=np.full((n,4),-1,dtype=np.int64)
        none=np.ones(m);load=np.zeros(m,np.int32)
        for round_id in range(4):
            if round_id:
                sweep(rng.permutation(n)[:n//8],off,cols,U,X,none,load,True)
            for turn in range(18):
                changes=sweep(rng.permutation(n),off,cols,U,X,none,load,False)
                if changes==0:break
            score=float(np.sum(1-none))
            if score>best:best=score;choice=X.copy()
            trace.append(dict(score=round(score,7),sweeps=turn+1,last_changes=int(changes)))
    menus=[[int(cols[a])for a in row if a>=0]for row in choice]
    return dict(menus=menus),dict(solve_status='FEASIBLE',method='三次独立起点和局部拆除重建。固定其余司机时按未覆盖概率，用分式规划逐个重排完整菜单。',bound=math.ceil(min(ub,m)*1e5+1)/1e5,
        limitations='上界按每名司机四个吸引力最高订单的接受概率相加，忽略曝光竞争和撞单。局部搜索不保证联合最优。原始行程无司机身份，供给和偏好系历史特征映射。',metrics=dict(seed=317,iterations=trace,arcs=int(off[-1])))

if __name__=='__main__':
    from check import run
    run('--build')

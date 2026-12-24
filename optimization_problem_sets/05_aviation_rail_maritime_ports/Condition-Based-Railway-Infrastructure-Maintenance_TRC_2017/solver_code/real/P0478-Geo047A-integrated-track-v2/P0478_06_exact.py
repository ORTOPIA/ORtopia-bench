"""Dual decomposition: nonanticipative per-site policies + exact spatial timetable subproblem."""
from common import *
import numpy as np
import gurobipy as gp
import itertools as it
from scipy.sparse import csr_matrix
sys.path.insert(0,str(CASE))
from solve import scheduler
d=read(CASE/'public/instance.json')
n=len(d['units'])
schedule=scheduler(d)
A=[];fees=[]
# All activity patterns allowed by type, capacity and one crew per window.
for r in range(4):
    for renew in it.combinations(range(n),r):
        jobs=tuple(j for j in range(n)if j not in renew)
        for z in range(1+min(6-2*r,3 if r else 6)):
            for tamp in it.combinations(jobs,z):
                a=[0]*n
                for j in renew:a[j]=2
                for j in tamp:a[j]=1
                layout=schedule(tuple(a))
                if layout:
                    A.append(tuple(a));fees.append(layout[0])
        if remaining()<40:sys.exit(0)
        if len(A)>20000:schedule.cache_clear()
schedule.cache_clear()
AA=np.array(A,dtype=np.int8);del A
F25=np.array(fees,dtype=np.int64);del fees
sparse=csr_matrix(np.concatenate((AA==1,AA==2),axis=1).astype(np.int64))
print('schedules',len(AA),flush=True)
units=d['units'];n=len(units)
seq=[v for v in it.product(range(3),repeat=5)if v.count(2)<=1 and v.count(1)<=2 and (1,1)not in zip(v,v[1:])]
paths=np.array(list(it.product(range(5),repeat=6)),dtype=np.int16);N=len(paths)
S=len(seq)
Y=np.array(seq,dtype=np.int32)
work=Y
active=(Y>0).astype(np.int32)
X=np.zeros((n,S,625),dtype=np.int32);unsafe=np.zeros_like(X)
for j,u in enumerate(units):
    all_r=np.array(u['drift'],np.int32)[paths]
    for i,q in enumerate(seq):
        x=u['con'];m=0;bad=False
        val=0
        for t,z in enumerate(q+(0,)):
            b=all_r[:,t]
            if z==0:x=x+b
            elif z==1:x=350+x//4+80*m+b//4;m+=1
            else:x=200+b//5;m=0
            val=val+x+4*d['gamma'][z]
            bad=bad|(x>1450)
        X[j,i]=val.reshape(625,25).sum(1)
        unsafe[j,i]=bad.reshape(625,25).sum(1)
# Merge actions from the same prefix by taking their min, then add up the five
# equiprobable observations. Work in unreduced integer scenario units throughout.
layers=[];current=seq
for t in range(4,-1,-1):
    prior=sorted(set(v[:t]for v in current))
    idx=np.array([[current.index(v+(a,)) if v+(a,)in current else -1 for a in (0,1,2)]for v in prior])
    layers.append(idx);current=prior

scale=1000

raw=read(OUT/next(t['evidence']for t in reversed([json.loads(s)for s in (OUT/'history.jsonl').read_text(encoding='utf8').splitlines()])if t.get('tag')=='spatial-decomposition'and t.get('improved')))['proof']
p=np.array(raw['per_period_prices'],dtype=np.int64)
q=np.array(raw['risk_prices'],dtype=np.int64)
print('largest physical price difference')
lookup={tuple(r):v for r,v in zip(AA,F25)}
mininc=10000000
for row,c0 in lookup.items():
    for i,z in enumerate(row):
        if z:
            drop=row[:i]+(0,)+row[i+1:]
            if drop not in lookup:raise RuntimeError('dropping treatment makes schedule infeasible')
            mininc=min(mininc,c0-lookup[drop])
print('mininc',mininc/25)
for j in range(n):
    pass
for i,sq in enumerate(seq):
    if np.sum(Y[i]>0)<2:continue
    zero=list(sq)
    zero[max(k for k,x in enumerate(sq)if x)]=0
    j=seq.index(tuple(zero))
    assert np.array_equal(unsafe[:,i],unsafe[:,j])
    assert np.all(X[:,i]>X[:,j])

del lookup
assert mininc>0
# The terminal comparison above proves strict dominance of the last repeated
# intervention for every observation prefix and every site's full history.
# Its omission depends only on how many interventions already occurred.
# From now on every site has at most one action, with stage benefit relative
# to an untreated site. A state is the untreated bit mask and observation node.
from fractions import Fraction as Fr
from numba import njit
import check
size=2**n
allmask=size-1
active_mask=((AA>0).astype(np.int32)@(1<<np.arange(n))).astype(np.int32)
ordered=np.argsort(active_mask,kind='stable').astype(np.int32)
head=np.searchsorted(active_mask[ordered],np.arange(size+1),side='left').astype(np.int32)
schedule_cost=F25*(scale//25)
discount=(schedule_cost[:,None]-sparse@p.T).min(axis=0)
Q=np.zeros((781,n,2),np.int64)
improvement=np.zeros_like(Q)
g0=np.zeros((781,n),np.int64)
value=np.zeros_like(g0)
before=np.zeros((781,),np.int64)
deadline=np.zeros(781,np.int64)
# Natural deterioration without treatment is monotone; the risk state becomes
# absorbing on the first late prefix. After any first intervention every
# remaining transition is safe by the dominance checks and state upper bounds.
dates=np.arange(5)
for j,u in enumerate(units):
    for i,plan in enumerate(seq):
        if sum(z!=0 for z in plan)==1:
            t=next(i for i,z in enumerate(plan)if z)
            untreated=paths[:,:t]
            max_x=u['con']+145*t
            assert 350+max_x//4+145//4+145*(5-t)<=1450
            assert 200+145//5+145*(5-t)<=1450
for t in range(4,-1,-1):
    start=d['stage_offsets'][t]
    count=5**t
    wt=N//count
    for z in (1,2):
        i=seq.index(tuple(z if h==t else 0 for h in dates))
        gain=(X[:,0]-X[:,i]).reshape(n,count,-1).sum(-1).T*scale
        improvement[start:start+count,:,z-1]=gain
    for idx in range(start,start+count):
        passive=value[5*idx+1:5*idx+6].sum(axis=0)
        bestnow=np.max(improvement[idx]-wt*p[t].reshape((2,n)).T,axis=1)
        value[idx]=np.maximum(passive,bestnow)
        g0[idx]=value[idx]-passive
        Q[idx]=passive[:,None]-improvement[idx]
        before[idx]=wt*discount[t]
        # Risk on arrival before the current intervention is based on the
        # remaining units and the first t observed shocks.
        for j,u in enumerate(units):
            h=paths[(idx-start)*wt,:t]
            if u['con']+sum(u['drift'][s]for s in h)>1450:deadline[idx]|=1<<j
last_dead=np.zeros((625,25),np.int32)
for j,u in enumerate(units):
    gt=(u['con']+np.array(u['drift'])[paths].sum(1)>1450).reshape(625,25)
    last_dead+=gt.astype(np.int32)<<j
base=int(X[:,0].sum())*scale
LB=int(base-value[0].sum()+N*sum(discount))
DEN=N*scale*1000
assert LB/DEN<=gapinfo()['value']+1e-9
s0=incumbent()
UB=int(Fr(check.evaluate(d,s0)['objective_exact'])*DEN)
print('interval',LB/DEN,UB/DEN,'upper budget',(UB-LB)/DEN,flush=True)

# Immediate Bellman lower bounds by the subset-minimum transform.
node_score=np.empty((31,len(AA)),np.int64)
order=np.empty((6,len(AA)),np.int32)
next_lb=np.zeros((6,size),np.int64)
@njit
def sums(g):
    v=np.zeros(1<<len(g),np.int64)
    for k in range(len(g)):
        for a in range(1<<k):v[(1<<k)+a]=v[a]+g[k]
    return v
for idx in range(31):
    t=0 if idx==0 else 1 if idx<6 else 2
    scores=(N//(5**t))*schedule_cost+sparse@Q[idx].T.reshape(-1)-before[idx]
    node_score[idx]=scores
    if idx<6:order[idx]=np.argsort(scores)
    if idx:
        L=np.full(size,10**17,np.int64)
        np.minimum.at(L,active_mask,scores)
        for level in range(n):
            ctl=L.reshape((-1,2,1<<level))
            np.minimum(ctl[:,1],ctl[:,0],out=ctl[:,1])
        L+=sums(g0[idx])
        assert L.min()>=0
        next_lb[(idx-1)//5]+=L
print('one-level root budget',next_lb[0,-1]/DEN,flush=True)
del X,unsafe,paths,ctl,L
# Supports in mask order permit direct subset enumeration.
aidx=np.full((len(AA),6),-1,np.int16)
for j,a in enumerate(AA):
    h=np.flatnonzero(a)
    aidx[j,:len(h)]=h+(a[h]-1)*n
@njit
def lowcost(g,mask):
    s=0
    for j in range(19):
        if mask>>j&1:s+=g[j]
    return s
@njit
def early(idx,mask,cap,fixed,order,node_score,active_mask,next_lb):
    out=[]
    for a in order[idx]:
        v=fixed+node_score[idx,a]
        if v>=cap:break
        used=active_mask[a]
        if used&mask!=used:continue
        rest=mask^used
        low=next_lb[idx,rest]
        if v+low<cap:out.append((v+low,v,int(a),int(rest)))
    return sorted(out)
@njit
def later(idx,mask,cap,fixed,head,ordered,node_score,aidx,cost,coef,offset,weight):
    out=[]
    sub=mask
    while True:
        best=cap;id0=-1
        for k in range(head[sub],head[sub+1]):
            a=ordered[k]
            if idx<31:q=node_score[idx,a]
            else:
                q=weight*cost[a]-offset
                for j in aidx[a]:
                    if j<0:break
                    q+=coef[j]
            if fixed+q<best:best=fixed+q;id0=a
        if id0!=-1:out.append((best,best,id0,mask^sub))
        if sub==0:break
        sub=(sub-1)&mask
    return sorted(out)
@njit
def last_emission(mask,cap,fixed,head,ordered,aidx,cost,coef,offset,weight,unsafe,penalty):
    best=cap;action=-1
    sub=mask
    while True:
        risk=0
        if penalty:
            for fail in unsafe:
                if fail&(mask^sub):risk+=penalty
        for k in range(head[sub],head[sub+1]):
            a=ordered[k]
            q=fixed+weight*cost[a]-offset+risk
            for j in aidx[a]:
                if j<0:break
                q+=coef[j]
            if q<best:best=q;action=a
        if sub==0:break
        sub=(sub-1)&mask
    return best,action
coef=Q.transpose(0,2,1).reshape(781,2*n).copy()

# Dominance of minimal physical intervals. For all batches up to three,
# explicitly check that the minimum work+piece-count also minimizes minutes.
for kind in (1,2):
    for num in (1,2,3):
        for jobs in it.combinations(tuple(u['id']for u in units),num):
            results=[]
            for split in it.product((0,1),repeat=num-1):
                blocks=[[jobs[0]-1,jobs[0]]]
                for k,flag in enumerate(split):
                    if flag:blocks.append([jobs[k+1]-1,jobs[k+1]])
                    else:blocks[-1][1]=jobs[k+1]
                if any(r-l>6 or (j>0 and blocks[j-1][1]>=l) for j,(l,r)in enumerate(blocks)):continue
                if any(l<u['id']<=r and u['id'] not in jobs for u in units for l,r in blocks):continue
                B=250
                for k,(l,r)in enumerate(blocks):
                    B+=1000+300*kind*(r-l)+12*((blocks[k+1][0]if k+1<len(blocks)else 72)-r)
                if B<=213*25:results.append((B+25*len(blocks),B))
            if results:assert min(results)[1]==min(z[1]for z in results)
memo={};calls=[0]*5;limit=N//5
def pareto(items):
    out={};best=10**18
    for r in sorted(items):
        if items[r][0]<best:
            best=items[r][0];out[r]=items[r]
    return out
def front(idx,t,mask,failed,cap):
    failed=failed or bool(deadline[idx]&mask)
    key=((idx*size+mask)<<1)|int(failed)
    cache=memo.get(key)
    if cache is not None and cache[0]>=cap:
        return {k:v for k,v in cache[1].items()if v[0]<cap}
    calls[t]+=1
    if t==2 and calls[t]%5000==0:
        print('partial',calls,len(memo),remaining(),flush=True)
        if remaining()<40 or len(memo)>800000:raise TimeoutError
    weight=N//(5**t)
    if failed and weight>limit:return {}
    fixed=lowcost(g0[idx],mask)
    result={}
    if t<=1:
        options=early(idx,mask,cap,fixed,order,node_score,active_mask,next_lb)
    else:
        options=later(idx,mask,cap,fixed,head,ordered,node_score,aidx,schedule_cost,coef[idx],before[idx],weight)
    original=cap
    for estimate,now,a,rest in options:
        if estimate>=cap:break
        if t==4:
            risk=weight if failed else int(np.count_nonzero(last_dead[idx-156]&rest))
            current={risk:(now,())}
        else:
            children=range(5*idx+1,5*idx+6)
            current={0:(now,())}
            for h in children:
                spare=cap-min(z[0]for z in current.values())
                avail=front(h,t+1,rest,failed,spare)
                fus={}
                for r,(c,sel)in current.items():
                    for r2,(c2,_,_)in avail.items():
                        if r+r2>limit or c+c2>=cap:continue
                        if r+r2 not in fus or c+c2<fus[r+r2][0]:fus[r+r2]=(c+c2,sel+(r2,))
                current=pareto(fus)
                if not current:break
        for r,(cost,sel)in current.items():
            if r not in result or cost<result[r][0]:result[r]=(cost,a,sel)
            if not r:cap=min(cap,cost)
    result=pareto(result)
    memo[key]=(original,result)
    return result
root=front(0,0,allmask,False,int(UB-LB)+1)
print('root',root,'calls',calls,'cache',len(memo))
if not root:raise RuntimeError('lost incumbent')
risk=min(root,key=lambda k:root[k][0])
A=[None]*781;S=[None]*781
def extract(idx,t,mask,failed,r):
    failed=failed or bool(deadline[idx]&mask)
    key=((idx*size+mask)<<1)|int(failed)
    cost,a,sel=memo[key][1][r]
    A[idx]=AA[a].tolist();S[idx]=schedule(tuple(A[idx]))[1]
    for child,bad in enumerate(sel):
        extract(5*idx+1+child,t+1,mask^int(active_mask[a]),failed,bad)
extract(0,0,allmask,False,risk)
candidate=dict(actions=A,possessions=S)
result=check.evaluate(d,candidate)
exact=Fr(LB+root[risk][0],DEN)
assert Fr(result['objective_exact'])==exact and result['safe_paths']==N-risk
print('objective',exact,float(exact),'risk',risk,'safe',N-risk)
submit(candidate,'完整情景树风险前沿动态规划')
if gapinfo()['value']!=result['objective']:raise RuntimeError('official mismatch')
bound(result['objective'],'exact-spatial-pareto','完整的整数风控动态规划。核对删去每处首次之后的重复施工可保持可行且严格降费。对每个可观测压力前缀和未施工位置集合，枚举实体可行班次、两工种和分段。联合失效路径计数按子树卷积，保留费用与失效计数的全部非支配点。只剪去成本下界超过已知可行值或失效路径超过 3125 的分支。',dict(exact_primal=str(exact),exact_dual=str(exact),denominator=DEN,price_base=LB,initial_bound=UB,patterns=len(AA),min_removal_fee25=int(mininc),calls=calls,root_front=[(int(k),int(v[0]))for k,v in root.items()],failed=risk,proof_status='OPTIMAL',prices=p.tolist()))

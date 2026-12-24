"""P0177 exact search with a single robot job per operation.

A metric shortcut allows each customer to be served exactly once, retaining
every boundary and removing duplicate internal visits. A nonempty truck set
is necessary with 22 customers and a single-visit robot. With >=2 robot
customers each flight must have distinct endpoints: the depot-to-depot
operation would be the only operation. Two nearest truck vertices therefore
give a lower bound by symmetry; with one robot also allow depot-to-depot.

We enumerate every truck customer subset and every tour whose Held-Karp
completion fits the threshold. For a fixed truck tour the budget in excess
of driving bounds the waiting in each operation. Every flight interval must
also leave the sum of the other flights' lower bounds. Replacing each such
bound by its shortest compatible interval duration as we go preserves this
necessary condition. Two flights must admit disjoint intervals (sharing a
rendezvous endpoint is allowed). We then re-solve every surviving tour by
exact rational subset DP without using the filters.
"""
import time,json,math,sys,os
from pathlib import Path
from numba import njit
import numpy as np
@njit
def tours(T):
    n=T.shape[0]-1
    N=1<<n
    tab=np.empty((N,n),np.float64)
    lg=np.zeros(N,np.int32)
    for i in range(n):lg[1<<i]=i
    # tab[S,i] minimum cost from i (in S) through S-i to depot; service of i excluded
    for m in range(1,N):
        tmp=m
        while tmp:
            b=tmp&-tmp;tmp-=b;i=lg[b]
            rest=m-b
            if rest==0:tab[m,i]=T[i+1,0];continue
            nxt=rest;best=1.e20
            while nxt:
                bb=nxt&-nxt;nxt-=bb;j=lg[bb]
                best=min(best,T[i+1,j+1]+tab[rest,j])
            tab[m,i]=best
    return tab,lg

@njit
def candidates(T,R,over,U,tab,lg):
    n=T.shape[0]-1
    N=1<<n
    ok=np.zeros(N,np.int8)
    bt=np.zeros(N)
    br=np.zeros(N)
    for m in range(N-1):
        tr=N-1-m
        rob=m;z=0.
        while rob:
            bit=rob&-rob;rob-=bit
            r=lg[bit]+1
            b1=R[r,0];b2=1.e20
            rem=tr
            while rem:
                b=rem&-rem;rem-=b;e=lg[b]+1
                u=R[r,e]
                if u<b1:b2=b1;b1=u
                elif u<b2:b2=u
            if m & (m-1)==0:b2=min(b2,2*R[r,0]-b1)
            z+=b1+b2+over
            if z>U:break
        if z>U:continue
        h=tr;t=1.e20
        while h:
            b=h&-h;h-=b
            j=lg[b]
            t=min(t,T[0,j+1]+tab[tr,j])
        if t>U:continue
        ok[m]=1;br[m]=z;bt[m]=t
    which=np.flatnonzero(ok)
    return which,bt[which],br[which]
@njit
def complete(T,R,over,tab,lg,robotset,U):
    n=T.shape[0]-1
    robot=np.empty(n,dtype=np.int64);nr=0
    mask=robotset
    while mask:
        bit=mask&-mask;mask-=bit
        robot[nr]=lg[bit]+1;nr+=1
    m=(1<<n)-1-robotset
    stack=np.zeros(n+2,np.int64);path=np.zeros(n+2,np.int64)
    rem=stack.copy();length=np.zeros(n+2)
    stack[0]=rem[0]=m
    h=0;cnt=0;survivors=[]
    flight=np.empty((nr,n+2))
    low=np.empty(nr);minsum=0.
    for k in range(nr):
        r=robot[k];best=1.e100
        for i in range(n+1):
            if i and (robotset>>(i-1))&1:continue
            for j in range(i):
                if j and (robotset>>(j-1))&1:continue
                best=min(best,R[r,i]+R[r,j]+over)
        if nr==1:best=min(best,2*R[r,0]+over)
        low[k]=best;minsum+=best
    ends=np.empty(nr,np.int64);starts=ends.copy()
    while h>=0:
        if stack[h]:
            bit=stack[h]&-stack[h];stack[h]-=bit;j=lg[bit];cost=length[h]+T[path[h],j+1]
            if cost+tab[rem[h],j]>U+1.e-7:continue
            h+=1
            length[h]=cost;path[h]=j+1;stack[h]=rem[h]=rem[h-1]-bit
            continue
        if rem[h]:
            h-=1;continue
        stop=h+1
        path[stop]=0;length[stop]=length[h]+T[path[h],0]
        h-=1;cnt+=1
        slack=U-length[stop]+1.e-7
        # Enumerate feasible launch/rendezvous intervals. Each robot's flight
        # must fit in the budget after charging minimum times for all others.
        total=minsum;okay=True
        for k in range(nr):
            r=robot[k];best=1.e100;sz=0
            earliest=stop+1;latest=-1
            maxflight=U-total+low[k]+1.e-7
            for j in range(stop+1):
                flight[k,j]=R[r,path[j]]
            for i in range(stop):
                start=flight[k,i]+over
                if start>maxflight:continue
                for j in range(i+1,stop+1):
                    ft=start+flight[k,j]
                    if ft>maxflight:continue
                    elapsed=length[j]-length[i]
                    if ft>elapsed+slack or elapsed>maxflight:continue
                    best=min(best,max(ft,elapsed))
                    sz+=1;earliest=min(earliest,j);latest=i
            if sz==0:
                okay=False;break
            ends[k]=earliest;starts[k]=latest
            for rr in range(k):
                if ends[rr]>latest and earliest>starts[rr]:
                    okay=False;break
            if not okay:break
            total+=best-low[k]
        if not okay:continue
        survivors.append(path[:stop+1].copy())
    return survivors,cnt

def exact_split(robots,path,T,R,over):
    """Exact rational operation DP on an entire truck tour, allowing every flight."""
    A=(1<<len(robots))-1
    nf=len(path)
    prefix=[0]
    for i,j in zip(path,path[1:]):prefix.append(prefix[-1]+T[i][j])
    dp=[{} for _ in path];dp[0][0]=(0,[])
    for i,s in enumerate(path[:-1]):
        for mask,(value,route) in dp[i].items():
            for j in range(i+1,nf):
                e=path[j];drive=prefix[j]-prefix[i]
                for k,r in enumerate(robots+[0]):
                    b=(1<<k)if r else 0
                    if mask&b or (not r and j!=i+1):continue
                    air=R[s][r]+R[r][e]+over if r else 0
                    val=value+max(drive,air)
                    if mask|b not in dp[j] or val<dp[j][mask|b][0]:
                        dp[j][mask|b]=(val,route+[(s,e,path[i+1:j],r,drive,air)])
    return dp[-1][A]


def main():
    import hashlib
    from fractions import Fraction as Q
    from model_constraints import check_solution
    name,src,dest,secs=sys.argv[1:]
    assert name=='P0177-large'
    deadline=min(float(os.getenv('OR_UNTIL','inf')),time.monotonic()+float(secs))-3
    raw=Path(src).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='fde46144a11a7f0d623b59d92258da6b353aacc83ef8f08424614fe283f0b80a'
    data=json.loads(raw,parse_float=Q)
    p=data['parameters']
    c=[p['v_0']]+data['sets']['N_c'];n=len(c)-1
    assert n==22 and p['p']==1 and len(data['sets']['K'])==1
    D=[[Q(p['distance_matrix_completed'][i][j]) for j in c] for i in c]
    assert all(D[i][j]==D[j][i] and D[i][j]>=0 and D[i][j]<=D[i][k]+D[k][j]
               for i in range(n+1) for j in range(n+1) for k in range(n+1))
    T=[[d*3600/p['v_truck']+(p['t_s'] if j else 0)for j,d in enumerate(row)]for row in D]
    R=[[d*3600/p['v_robot'] for d in row]for row in D]
    over=p['t_l']+p['t_u']+p['t_s']
    # All the additions, comparisons and subtractions in the filters below
    # use integers represented exactly by binary64 (sums below 2**53).
    scale=10**8
    floor=lambda M:np.array([[int(z*scale) for z in row] for row in M],dtype=np.int64)
    t=floor(T);r=floor(R);oh=int(over*scale)
    assert max(int(t.max()),int(r.max()),oh)*1000<2**53
    # A threshold, not an assumed feasible objective. Only a replayed feasible
    # tour below this limit can complete the global proof.
    U=1577732*(scale//1000)
    tab,lg=tours(t)
    which,bt,br=candidates(t,r,oh,U,tab,lg)
    print('eligible robot sets',len(which),flush=True)
    best=None;total=0;filtered=0;exhausted=True
    for idx in np.argsort(which):
        if time.monotonic()>deadline:
            exhausted=False;break
        m=int(which[idx])
        survivors,ct=complete(t,r,oh,tab,lg,m,U)
        total+=ct;filtered+=len(survivors)
        robots=[i+1 for i in range(n) if (m>>i)&1]
        for a in survivors:
            path=list(map(int,a))
            value,route=exact_split(robots,path,T,R,over)
            if best is None or value<best:
                best=value
                ops=[dict(start=c[i],end=c[j],truck=[c[x]for x in h],robot=[c[z]]if z else [],
                    truck_duration=float(drive),robot_duration=float(air),cost=float(max(drive,air)))
                    for i,j,h,z,drive,air in route]
                answer=dict(operations=ops,objective_value=float(value))
                check=check_solution(json.loads(raw),answer)
                assert check['passed'],check
                Path('candidate.json').write_text(json.dumps(answer))
    assert best is not None and best*scale<U
    result=dict(method='Exhaustive truck-customer subset Held-Karp completion, all compatible tours, disjoint flight interval pruning and rational robot subset DP.',
                upper_bound=str(best),objective_fraction=str(best),all_subsets=1<<n,eligible_subsets=len(which),
                tours=total,exact_split_tours=filtered,exhausted=exhausted,threshold_units=U,units_per_second=scale)
    if exhausted:
        result.update(lower_bound=str(best),exact_equality=True)
    print(result,flush=True)
    Path(dest).write_text(json.dumps(result,allow_nan=False))

if __name__=='__main__':main()

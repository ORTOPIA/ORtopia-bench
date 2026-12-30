"""Original-domain verifier. This file is self-contained for the registered instance."""
from pathlib import Path
import json,math,hashlib
from decimal import Decimal
from fractions import Fraction as F
def require(c, reason):
    if not c:raise ValueError(reason)
def real(v):
    require(type(v) in (int,float,Decimal,str,F),'expected a finite decimal or rational')
    return F(str(v))
def binary(v):
    require(type(v) is int and v in (0,1),'binary domain')
    return v
def check(pid,instance,solution,scratch):
    if not __debug__:return {'passed':None,'category':'check_error','reason':'Python assertions disabled'}
    try:
        instance=Path(instance);solution=Path(solution)
        require(pid=='P0011','wrong model')
        data=instance.read_bytes()
        require(hashlib.sha256(data).hexdigest()=='f47d7eeeba7e9708f4805389a71c389572dea24793a10230a94e9b39740191d8','registered instance digest')
        obj=json.loads(data,parse_float=Decimal)
        pkt=json.loads(solution.read_bytes(),parse_float=Decimal)
        require(pkt.get('problem_id',pid)==pid and pkt.get('instance_id','P0011-SP-cargo-cycle-single-plug')=='P0011-SP-cargo-cycle-single-plug','instance binding')
        if 'instance_sha256' in pkt:require(pkt['instance_sha256']=='f47d7eeeba7e9708f4805389a71c389572dea24793a10230a94e9b39740191d8','wrong candidate input')
        value,detail=evaluate(obj,pkt['decisions'],instance.parent,solution.parent)
        cost=float(value)
        require(math.isfinite(cost),'objective not finite')
        return dict(passed=True,category='verified',value=cost,score_text=str(value),details=detail,optimality_checked=False)
    except FileNotFoundError as e:return dict(passed=None,category='missing_artifact',reason=str(e)[:240])
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError,OverflowError,StopIteration) as e:
        return dict(passed=False,category='invalid_candidate',reason=str(e)[:300] or 'constraint violation')

from itertools import product
def decode(x,d):
    # Optional legacy shorthand. Native coordinates use the original seconds,
    # metres and grams, and the full arbitrary binary arcs/owners/orders.
    if 'vehicles' not in d and 'paths' not in d:return d
    require(set(d)<={'vehicles','wait'} or set(d)<={'paths','wait'},'ambiguous encoding')
    vs=d.get('vehicles',d.get('paths'));wait=list(map(real,d.get('wait',[0]*22)))
    require(len(wait)==22 and len(vs)<=2 and wait[0]==wait[19]==0,'vehicle or waiting index')
    arr=[0]*22;beg=arr.copy();B=x['battery'];y=[B]*22;u=[0]*22
    y[19]=0
    owners=[[1,1] if i in (0,19) else [0,0] for i in range(22)]
    q=[0]+x['grams']+[-v for v in x['grams']]+[0,0,0]
    arcs=[];used=set();pads=[]
    for k,v in enumerate(vs):
        require(set(v)=={'path'},'use native encoding for explicit service times')
        path=v['path']
        require(len(path)>=2 and path[0]==0 and path[-1]==19,'depot endpoints')
        i=0
        for pos,j in enumerate(path[1:]):
            require(type(j)is int and ((j in range(1,19) or j in (20,21)) if pos<len(path)-2 else j==19),'node or endpoint')
            if j in (20,21):
                require(len(pads)<2,'session count')
                if j in pads:j=41-j
                pads.append(j)
            arcs.append([i,j]);r=x['distance'][min(i,20)][min(j,20)]
            dur=real(x['service'][i]) if i<20 else (B-y[i])/real(x['charge_rate'])
            eta=beg[i]+dur+F(r,x['speed'])
            if j==19:
                arr[j]=beg[j]=max(arr[j],eta)
                continue
            require(j not in used,'duplicate visit');used.add(j)
            owners[j][k]=1;arr[j]=eta;beg[j]=eta+wait[j]
            y[j]=(B if i>=20 else y[i])-r;u[j]=u[i]+q[i]
            i=j
    require(all(wait[i]==0 for i in set(range(22))-used),'wait at unused slot')
    w=[[int((arr[i],beg[i],i)<(arr[j],beg[j],j)) for j in range(22)] for i in range(22)]
    return dict(x=arcs,w=w,z=owners,y=y,u=u,tau=arr,start=beg)
def evaluate(x,d,images,folder):
    d=decode(x,d)
    require(set(d)=={'x','w','z','y','u','tau','start'},'incomplete native variables')
    B=x['battery'];C=x['load_limit'];M=x['M'];D=x['distance']
    O=set(range(1,19));P=set(range(1,10));S={20,21};A=O|S;I={0}|A;J={19}|A;N=range(22);K=range(2)
    q=[0]+x['grams']+[-v for v in x['grams']]+[0,0,0]
    srv=x['service']+[0];latest=x['latest']+[x['latest'][-1]]
    require(x['vehicles']==x['sessions']==2 and len(O)==2*len(x['grams']),'instance dimensions')
    arcs=set()
    for i,j in d['x']:
        require(type(i)is int and type(j)is int and i in I and j in J and i!=j and (i,j) not in arcs,'binary arcs and no loops')
        arcs.add((i,j))
    y,u,T,G=([real(v) for v in d[k]] for k in ('y','u','tau','start'))
    require(all(len(t)==22 and min(t)>=0 for t in (y,u,T,G)),'(29) nonnegativity and length')
    W,Z=d['w'],d['z']
    for t,w in ((W,22),(Z,2)):
        require(len(t)==22 and all(len(row)==w for row in t),'binary matrix dimensions')
        for row in t:
            for v in row:binary(v)
    dur=[(B-y[i])/real(x['charge_rate']) if i in S else srv[i] for i in N]
    for i in A:
        out=sum((i,j) in arcs for j in J);enter=sum((j,i) in arcs for j in I)
        require(out==enter and out<=1 and (i in S or out==1),'(2)-(5) degree')
        require(u[i]<=C and sum(Z[i])==out,'(7),(12),owner')
        require(T[i]<=G[i],'(18) service before arrival')
    for i in N:
        require(y[i]<=B and G[i]<=latest[i],'(16),(19) energy or time window')
    for i in P:require(G[i]+srv[i]<=T[i+9] and Z[i]==Z[i+9],'(13),(17) same vehicle pickup precedence')
    for k in K:
        for i in O:require(Z[i][k]<=Z[0][k],'(8) owner')
        for i,j in product(A,A):
            if i!=j:require(Z[i][k]+Z[j][k]<=3-int((0,i)in arcs)-int((0,j)in arcs),'(9) departures')
            require(Z[i][k]+int((i,j)in arcs)-1<=Z[j][k],'(11) owner continuity')
    same={tuple(sorted((i,j))) for group in x['same_site_groups'] for i in group for j in group if i!=j}
    for i,j in product(N,N):
        require(T[j]-T[i]<=M*W[i][j],'(24) FIFO order')
        if i==j:continue
        require(W[i][j]+W[j][i]==1,'(25) tie or arrival order')
        if tuple(sorted((i,j))) in same or (i in S and j in S):
            require(M*(W[i][j]-1)<=G[j]-G[i]-dur[i],'(26),(27) station conflict')
    total=0
    for i,j in product(I,J):
        v=int((i,j) in arcs);r=D[min(i,20)][min(j,20)]
        total+=v*r
        require(u[i]+q[i]-C*(1-v)<=u[j],'(6) capacity propagation')
        require(2*v<=sum(Z[i])+sum(Z[j]),'(10) owner')
        if i in O or i==0:require(y[j]<=y[i]-r+M*(1-v),'(14) energy')
        if i in S or i==0:require(y[j]<=B-r+M*(1-v),'(15) full charge')
        eta=G[i]+dur[i]+F(r,x['speed'])
        require(eta<=T[j]+M*(1-v) and (j==19 or T[j]<=eta+M*(1-v)),'(20)-(23) travel timing')
    wait=sum(G[i]-T[i] for i in A)
    return real(x['lambda_distance'])*total+real(x['lambda_wait'])*wait,dict(distance=total,wait_seconds=str(wait),charge_visits=sum(sum(Z[k]) for k in S),arcs=len(arcs))

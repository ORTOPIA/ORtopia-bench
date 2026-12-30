"""P0161 H001. Choose flight calendars, assign aircraft and optimize passenger bookings.
Python 3.10+, NumPy, SciPy. The candidate calendar pool contains no aircraft assignment
or passenger assignments. The integer program below selects assignments and bookings."""
from pathlib import Path
import os,sys,json,hashlib,warnings
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import csr_matrix
from collections import defaultdict

def catalog(d,a):
    # Enumerate the official flight and booking ids in lexicographic order.
    V,N,H,T=d['stations'],d['aircraft'],d['horizon'],d['turn']
    travel=a['travel']
    gap=travel.copy()+T
    np.fill_diagonal(gap,0)
    for k in range(V):
        gap=np.minimum(gap,gap[:,k,None]+gap[k,None,:])
    id=np.full((N,V,V,H),-1,dtype=np.int32)
    clock=np.arange(H)[None,:]
    base=a['base'][:,None]
    count=0
    for i,j in zip(*np.nonzero(travel)):
        legal=(clock>=T+gap[base,i]) & (clock+travel[i,j]+gap[j,base]<=H)
        legal&=a['energy'][:,i,j,None]<=a['battery'][:,None]-d['minimum_soc']
        nn,tt=np.where(legal)
        id[nn,i,j,tt]=np.arange(count,count+len(nn))
        count+=len(nn)
    def bookings(needed):
        ids={}
        counter=0
        for z,(i,fin) in enumerate(zip(a['origin'],a['destination'])):
            tick=np.arange(a['request'][z],min(H-1,a['latest'][z])+1)
            seat=a['seats'][:,None]>=a['people'][z]
            for j in range(V):
                if i==j or (fin!=j and not a['transfer_allowed'][z]):
                    continue
                legal=(id[:,i,j,tick]>=0)&seat
                if j!=fin:
                    out=tick+travel[i,j]+T
                    legal&=(out[None,:]<H)&(id[:,j,fin,np.minimum(H-1,out)]>=0)
                    power=a['energy'][:,i,j]+a['energy'][:,j,fin]
                    maxpower=a['battery']-d['minimum_soc']+T*a['primary'][j]*a['charge_rate']
                    legal&=(power<=maxpower)[:,None]
                if (z,j) in needed:
                    nn,kk=np.where(legal)
                    for r,(b,k) in enumerate(zip(nn,kk)):
                        key=(int(b),int(tick[k]))
                        if key in needed[z,j]:
                            ids[(z,j)+key]=counter+r
                counter+=int(legal.sum())
        return ids
    return id,bookings

def solve(path,calendar):
    d=json.loads(path.read_bytes())
    assert d['problem']=='P0161' and d['case']=='H001'
    file=path.with_name('data.npz')
    assert hashlib.sha256(file.read_bytes()).hexdigest()==d['array_sha256']=='48199d0605f48f9f113b0016771271ed7d3efe52f60d0986ff89ba038051ab98'
    a=dict(np.load(file,allow_pickle=False))
    ids,booking_ids=catalog(d,a)
    N,V,H,T=d['aircraft'],d['stations'],d['horizon'],d['turn']
    obj=[];rows=[];lo=[];hi=[];vars=[];tickets=[]
    aircraft=[[]for _ in range(N)];party=[[]for _ in a['fare']]
    ground=defaultdict(list);air=defaultdict(list)
    def add(row,lb,ub):
        rows.append(row);lo.append(lb);hi.append(ub)
    for plan in calendar:
        home=plan[0][0]
        assert len(plan)>=2 and len(plan)<=d['route_slots'] and plan[-1][1]==home
        for ac in np.flatnonzero(a['base']==home):
            cap=int(a['battery'][ac]);soc=cap;last=0;node=home
            route=[];cost=0;ok=True
            for i,j,t in plan:
                assert i==node and t>=last+T
                soc=min(cap,soc+(t-last)*a['charge_rate'][ac]*a['primary'][i])-a['energy'][ac,i,j]
                if soc<d['minimum_soc'] or ids[ac,i,j,t]<0:
                    ok=False;break
                last=t+a['travel'][i,j];node=j;route.append(int(ids[ac,i,j,t]));cost+=int(a['cost'][ac,i,j])
            if not ok:continue
            x=len(obj);obj.append(cost)
            aircraft[ac].append(x);vars.append((x,route))
            weight=[[(x,-int(a['seats'][ac]))] for _ in plan]
            quota=[[(x,-2)] for _ in plan]
            last=0
            for l,(i,j,t) in enumerate(plan):
                arr=t+a['travel'][i,j]
                for w in range(last,t):ground[i,w].append(x)
                for w in range(t,arr):air[i,j,w].append(x)
                active=(a['origin']==i)&(a['request']>=last)&(a['request']<=t)&(a['latest']>=t)&(a['people']<=a['seats'][ac])
                for z in np.flatnonzero(active):
                    fin=a['destination'][z];use=[l]
                    if j!=fin:
                        if not a['transfer_allowed'][z] or l+1>=len(plan) or plan[l+1]!=(j,fin,arr+T):continue
                        use.append(l+1)
                    y=len(obj);obj.append(-int(a['fare'][z]+a['penalty'][z]));tickets.append((y,(z,j,ac,t)));party[z].append(y)
                    for k in use:
                        weight[k].append((y,int(a['people'][z])));quota[k].append((y,1))
                last=arr
            for w in range(last,H):ground[home,w].append(x)
            for row in weight+quota:
                if len(row)>1:add(row,-np.inf,0)
    for body in aircraft:add([(x,1)for x in body],1,1)
    for body in party:
        if len(body)>1:add([(y,1)for y in body],0,1)
    sets={}
    for table in (air,ground):
        for idx,values in table.items():
            limit=int(a['pads'][idx[0]] if table is ground else a['corridor'][idx[0],idx[1]])
            if len(values)>limit:
                key=tuple(values);sets[key]=min(limit,sets.get(key,limit))
    for body,lim in sets.items():add([(y,1)for y in body],0,lim)
    col=[];coeff=[];ptr=[0]
    for row in rows:
        for k,val in row:col.append(k);coeff.append(val)
        ptr.append(len(col))
    mat=csr_matrix((coeff,col,ptr),shape=(len(rows),len(obj)),dtype=float)
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore',message='Unrecognized options detected')
        ans=milp(obj,integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(mat,lo,hi),options={'mip_rel_gap':0.,'threads':1})
    assert ans.success
    chosen=ans.x>.5
    flights=sorted(j for x,route in vars if chosen[x] for j in route)
    needed=defaultdict(set)
    for y,(z,j,b,t) in tickets:
        if chosen[y]:needed[z,j].add((b,t))
    code=booking_ids(needed)
    selected=sorted(int(code[k]) for y,k in tickets if chosen[y])
    return dict(decisions=dict(flights=flights,tickets=selected))


calendar=[((0, 2, 16), (2, 4, 40), (4, 9, 66), (9, 0, 83)), ((0, 2, 17), (2, 0, 36), (0, 1, 55), (1, 5, 72), (5, 1, 91), (1, 0, 110)), ((0, 3, 11), (3, 11, 46), (11, 6, 60), (6, 0, 96)), ((0, 4, 10), (4, 1, 31), (1, 5, 52), (5, 2, 71), (2, 1, 95), (1, 0, 109)), ((0, 4, 10), (4, 1, 31), (1, 5, 54), (5, 2, 73), (2, 1, 97), (1, 0, 111)), ((0, 5, 11), (5, 4, 25), (4, 7, 45), (7, 11, 59), (11, 0, 87)), ((0, 8, 10), (8, 6, 35), (6, 1, 61), (1, 0, 98)), ((0, 8, 12), (8, 6, 37), (6, 1, 61), (1, 0, 90)), ((0, 10, 10), (10, 3, 27), (3, 11, 57), (11, 0, 71)), ((0, 10, 10), (10, 3, 27), (3, 11, 57), (11, 0, 73)), ((1, 0, 16), (0, 5, 33), (5, 9, 47), (9, 0, 73), (0, 1, 100)), ((1, 2, 24), (2, 1, 50), (1, 11, 64), (11, 1, 97)), ((1, 4, 10), (4, 9, 31), (9, 5, 48), (5, 7, 74), (7, 2, 92), (2, 1, 116)), ((1, 5, 10), (5, 4, 29), (4, 5, 49), (5, 0, 69), (0, 5, 83), (5, 10, 97), (10, 1, 114)), ((1, 7, 10), (7, 12, 31), (12, 0, 59), (0, 13, 85), (13, 1, 111)), ((1, 7, 16), (7, 2, 37), (2, 0, 63), (0, 7, 82), (7, 1, 101)), ((1, 7, 16), (7, 2, 37), (2, 7, 63), (7, 2, 90), (2, 1, 114)), ((1, 7, 16), (7, 2, 39), (2, 0, 63), (0, 7, 82), (7, 1, 101)), ((1, 7, 18), (7, 5, 43), (5, 11, 61), (11, 1, 97)), ((1, 9, 10), (9, 0, 36), (0, 12, 67), (12, 1, 93)), ((1, 10, 21), (10, 1, 37), (1, 7, 53), (7, 5, 74), (5, 1, 92)), ((1, 11, 15), (11, 3, 48), (3, 7, 63), (7, 0, 90), (0, 1, 109)), ((1, 11, 16), (11, 3, 50), (3, 7, 67), (7, 1, 94)), ((1, 12, 14), (12, 5, 33), (5, 11, 61), (11, 1, 97)), ((1, 13, 10), (13, 1, 29), (1, 7, 51), (7, 12, 72), (12, 1, 99)), ((1, 13, 11), (13, 1, 31), (1, 7, 51), (7, 12, 72), (12, 1, 99)), ((1, 13, 22), (13, 2, 41), (2, 7, 61), (7, 0, 90), (0, 1, 113)), ((1, 13, 23), (13, 2, 42), (2, 0, 63), (0, 7, 82), (7, 1, 101)), ((1, 13, 23), (13, 2, 42), (2, 7, 62), (7, 0, 90), (0, 1, 113)), ((2, 0, 14), (0, 6, 33), (6, 3, 59), (3, 2, 91)), ((2, 0, 15), (0, 6, 34), (6, 3, 59), (3, 2, 91)), ((2, 0, 15), (0, 6, 34), (6, 3, 59), (3, 2, 93)), ((2, 0, 19), (0, 3, 38), (3, 5, 73), (5, 2, 108)), ((2, 1, 10), (1, 8, 24), (8, 4, 49), (4, 6, 64), (6, 0, 86), (0, 2, 111)), ((2, 1, 10), (1, 9, 25), (9, 5, 51), (5, 7, 77), (7, 2, 95)), ((2, 1, 14), (1, 9, 28), (9, 2, 54), (2, 13, 84), (13, 2, 105)), ((2, 1, 15), (1, 9, 32), (9, 4, 58), (4, 13, 75), (13, 2, 100)), ((2, 1, 18), (1, 0, 32), (0, 6, 49), (6, 0, 74), (0, 2, 99)), ((2, 1, 20), (1, 0, 34), (0, 6, 51), (6, 0, 76), (0, 2, 101)), ((2, 5, 14), (5, 3, 35), (3, 9, 73), (9, 2, 93)), ((2, 5, 14), (5, 10, 35), (10, 8, 52), (8, 13, 72), (13, 2, 98)), ((2, 5, 17), (5, 3, 38), (3, 9, 73), (9, 2, 93)), ((2, 12, 14), (12, 5, 35), (5, 7, 77), (7, 2, 95)), ((2, 12, 14), (12, 8, 35), (8, 5, 59), (5, 1, 91), (1, 2, 110)), ((3, 0, 21), (0, 5, 60), (5, 10, 74), (10, 3, 91)), ((3, 0, 21), (0, 5, 60), (5, 10, 75), (10, 3, 92)), ((3, 4, 27), (4, 1, 52), (1, 7, 74), (7, 3, 102)), ((3, 4, 29), (4, 1, 54), (1, 7, 75), (7, 3, 102)), ((3, 5, 22), (5, 0, 57), (0, 11, 71), (11, 3, 107)), ((3, 5, 23), (5, 1, 58), (1, 3, 83)), ((3, 6, 10), (6, 0, 47), (0, 11, 72), (11, 3, 108)), ((3, 6, 10), (6, 2, 42), (2, 3, 78)), ((3, 6, 11), (6, 9, 43), (9, 0, 67), (0, 3, 95)), ((3, 6, 12), (6, 0, 47), (0, 11, 72), (11, 3, 108)), ((3, 7, 10), (7, 12, 37), (12, 0, 62), (0, 3, 95)), ((3, 7, 10), (7, 13, 37), (13, 1, 63), (1, 3, 92)), ((3, 7, 12), (7, 12, 42), (12, 0, 67), (0, 3, 95)), ((3, 10, 12), (10, 2, 41), (2, 7, 61), (7, 3, 85)), ((3, 11, 10), (11, 7, 24), (7, 10, 52), (10, 7, 70), (7, 3, 85)), ((4, 0, 12), (0, 5, 33), (5, 9, 47), (9, 0, 73), (0, 4, 100)), ((4, 0, 13), (0, 3, 37), (3, 6, 72), (6, 4, 106)), ((4, 0, 13), (0, 3, 39), (3, 6, 75), (6, 4, 108)), ((4, 2, 12), (2, 5, 37), (5, 1, 58), (1, 9, 77), (9, 4, 103)), ((4, 2, 13), (2, 1, 38), (1, 7, 52), (7, 5, 73), (5, 7, 91), (7, 4, 115)), ((4, 2, 13), (2, 5, 43), (5, 0, 64), (0, 4, 78)), ((4, 3, 14), (3, 8, 39), (8, 1, 60), (1, 8, 89), (8, 4, 115)), ((4, 5, 10), (5, 7, 30), (7, 0, 48), (0, 2, 67), (2, 5, 86), (5, 4, 107)), ((4, 6, 10), (6, 3, 32), (3, 8, 64), (8, 4, 85), (4, 10, 100), (10, 4, 115)), ((4, 6, 10), (6, 3, 32), (3, 8, 64), (8, 7, 89), (7, 4, 106)), ((4, 6, 20), (6, 2, 42), (2, 1, 75), (1, 8, 89), (8, 4, 114)), ((4, 8, 12), (8, 10, 27), (10, 6, 47), (6, 9, 79), (9, 4, 103)), ((5, 0, 10), (0, 5, 33), (5, 1, 47), (1, 4, 66), (4, 5, 93)), ((5, 0, 10), (0, 13, 26), (13, 7, 52), (7, 1, 87), (1, 5, 108)), ((5, 0, 15), (0, 5, 31), (5, 1, 45), (1, 4, 64), (4, 0, 89), (0, 5, 110)), ((5, 1, 10), (1, 4, 29), (4, 5, 50), (5, 4, 70), (4, 5, 90)), ((5, 1, 10), (1, 4, 29), (4, 5, 50), (5, 4, 70), (4, 5, 94)), ((5, 1, 11), (1, 4, 30), (4, 6, 59), (6, 0, 81), (0, 5, 109)), ((5, 2, 10), (2, 4, 38), (4, 3, 63), (3, 5, 88)), ((5, 2, 10), (2, 4, 41), (4, 9, 66), (9, 0, 83), (0, 5, 110)), ((5, 2, 10), (2, 13, 31), (13, 3, 51), (3, 5, 93)), ((5, 2, 14), (2, 4, 37), (4, 3, 62), (3, 5, 93)), ((5, 2, 14), (2, 7, 38), (7, 3, 62), (3, 5, 89)), ((5, 2, 16), (2, 5, 44), (5, 0, 65), (0, 8, 79), (8, 5, 104)), ((5, 2, 19), (2, 4, 41), (4, 9, 66), (9, 0, 83), (0, 5, 116)), ((5, 7, 22), (7, 3, 40), (3, 8, 76), (8, 5, 97)), ((5, 7, 27), (7, 3, 45), (3, 5, 95)), ((5, 7, 27), (7, 3, 45), (3, 8, 79), (8, 5, 104)), ((5, 10, 20), (10, 1, 37), (1, 7, 53), (7, 5, 74), (5, 1, 92), (1, 5, 111)), ((5, 13, 10), (13, 2, 37), (2, 4, 62), (4, 0, 88), (0, 5, 109)), ((6, 2, 18), (2, 3, 51), (3, 6, 87)), ((6, 4, 15), (4, 13, 37), (13, 5, 63), (5, 6, 90)), ((6, 7, 11), (7, 13, 31), (13, 5, 63), (5, 6, 90)), ((6, 7, 15), (7, 13, 35), (13, 5, 63), (5, 6, 90)), ((6, 7, 21), (7, 13, 47), (13, 0, 73), (0, 6, 99)), ((6, 7, 25), (7, 13, 47), (13, 0, 73), (0, 6, 100)), ((6, 8, 25), (8, 4, 49), (4, 10, 64), (10, 5, 81), (5, 6, 98)), ((6, 9, 10), (9, 0, 34), (0, 10, 64), (10, 5, 81), (5, 6, 98)), ((6, 12, 10), (12, 2, 45), (2, 13, 67), (13, 6, 87)), ((6, 12, 11), (12, 2, 46), (2, 13, 68), (13, 6, 88)), ((6, 13, 14), (13, 1, 50), (1, 5, 69), (5, 6, 92)), ((7, 0, 21), (0, 10, 40), (10, 4, 57), (4, 3, 72), (3, 7, 99)), ((7, 0, 26), (0, 10, 45), (10, 3, 69), (3, 7, 99)), ((7, 4, 10), (4, 5, 25), (5, 1, 48), (1, 7, 67), (7, 1, 88), (1, 7, 109)), ((7, 4, 10), (4, 6, 24), (6, 8, 46), (8, 6, 70), (6, 4, 94), (4, 7, 116)), ((7, 4, 11), (4, 6, 25), (6, 8, 49), (8, 5, 73), (5, 10, 98), (10, 7, 115)), ((7, 4, 11), (4, 6, 25), (6, 8, 49), (8, 5, 74), (5, 7, 112)), ((7, 4, 15), (4, 3, 29), (3, 12, 54), (12, 10, 83), (10, 7, 104)), ((7, 6, 18), (6, 1, 38), (1, 6, 67), (6, 7, 99)), ((7, 6, 18), (6, 1, 38), (1, 6, 70), (6, 7, 99)), ((7, 11, 10), (11, 3, 38), (3, 6, 52), (6, 7, 89)), ((7, 11, 10), (11, 3, 38), (3, 6, 53), (6, 7, 89))]

if __name__=='__main__':
    result=solve(Path(sys.argv[1]),calendar)
    Path(sys.argv[2]).write_text(json.dumps(result,separators=(',',':')),'utf8')

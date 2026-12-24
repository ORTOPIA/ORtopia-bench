"""P0110 integer origin timetable with exact passenger replay.
1 time tick = 1/600 minute. The 110 operating data use half-minute
nominal offsets, and boarding/alighting extras 5/6 ticks respectively.
"""
import itertools,json,math,sys,time,collections
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache

def ceildiv(a,b):return (a+b-1)//b
def roundup(x):return int(round(x))

class Bus:
    def __init__(self,data):
        self.data=data;op=data['operational_parameters'];z=data['completed_operating_data'];mp=data['optimization_model_parameters']
        self.cap=op['vehicle_load_capacity_threshold_pax'];self.n=op['total_number_of_trips_n']
        self.fleet=mp['vehicle_parameters']['initial_fleet_size']
        self.horizon=z['operation_duration_min'];self.start=-z['planning_start_absolute_min']
        self.lmin=op['minimum_layover_time_min'];self.lmax=op['maximum_layover_time_min']
        assert (op['boarding_time_per_passenger_s'],op['alighting_time_per_passenger_s'])==(.5,.6)
        assert mp['initial_timetable']['planned_headway_peak_min']==6
        S=data['route_parameters']['stops'];self.visit=list(range(10))+list(reversed(range(10)))
        self.base=[roundup(600*S[i]['dwell_time_min']) for i in self.visit]
        assert set(self.base)=={300,600} and self.base[0]==self.base[-1]==600
        self.off=[0]
        for j in range(1,20):
            t=z['terminal_turnaround_min'] if j==10 else S[min(self.visit[j],self.visit[j-1])]['running_time_to_next_min']
            self.off.append(self.off[-1]+roundup(t*600)+self.base[j])
        assert self.off[-1]==36000 and self.lmin==3 and all(v%300==0 for v in self.off)
        self.p=z['passengers'];self.N=len(self.p)
        self.ori=[];self.end=[];self.ready=[];self.rank=[]
        for i,p in enumerate(self.p):
            assert p['id']==i and type(p['arrival_min'])is int
            s,t=p['origin'],p['destination']
            if s>t:s,t=19-s,19-t
            assert s<t
            self.ori.append(s);self.end.append(t)
            self.ready.append(600*p['arrival_min']-self.off[s])
            self.rank.append((not p['booked'],p['arrival_min'],i))
        self.ord=sorted(range(self.N),key=self.ready.__getitem__)
        self.rel=[ceildiv(self.ready[k],600)for k in self.ord]
        weights=mp['objective_weights'];norm=z['objective_normalization']
        self.ww=F(str(weights['w1']))/(600*norm[0]);self.dw=F(str(weights['w2']))/norm[1];self.vw=F(str(weights['w3']))/norm[2]
        self.scale=math.lcm(self.ww.denominator,self.dw.denominator,self.vw.denominator)
        self.wp=int(self.scale*self.ww);self.dp=int(self.scale*self.dw);self.vp=int(self.scale*self.vw)
        self.dwell1=[j for j in range(20)if self.base[j]==600]

    @lru_cache(maxsize=120000)
    def trip(self,eligible):
        # In the less-than-half-minute regime the ready set is fixed.
        by=[[]for j in range(20)];off=[[]for j in range(20)]
        for k in eligible:by[self.ori[k]].append(k)
        load=0;extra=0;offset=[];pending=[];rows=[];wait=0
        for j in range(20):
            load-=len(off[j])
            queue=sorted(by[j],key=self.rank.__getitem__);ride=queue[:self.cap-load]
            pending+=queue[self.cap-load:]
            load+=len(ride)
            for k in ride:off[self.end[k]].append(k)
            inc=max(len(ride)*5,len(off[j])*6)
            aextra=extra if j else -inc
            if j:extra+=inc
            offset.append((aextra,extra));rows.append((ride,off[j],load))
            for k in ride:wait+=extra-self.ready[k]
        return tuple(sorted(pending)),tuple(offset),wait,tuple(rows)

    def gap(self,prev,cur):
        return max(ceildiv(3600+self.base[j]+prev[j][1]-cur[j][0],600)for j in range(20))

    def span(self,m):
        # Any m+1 departures must reuse one vehicle, and one cycle needs >=62.
        q,r=divmod(self.n-1,m)
        return max(7*(self.n-1),62*q+7*r)

    def candidate(self,plan):
        import solver_repaired as sr
        trips=[];total=0
        for i,(t,car,rec) in enumerate(plan):
            old,links=car
            _,offset,wait,rows=rec;st=[]
            for j,((A,D),(B,E,C)) in enumerate(zip(offset,rows)):
                arr=t+(self.off[j]-self.base[j]+A)/600;dep=t+(self.off[j]+D)/600
                st.append(dict(visit=j,physical_stop=self.visit[j],arrival=arr,departure=dep,dwell=dep-arr,boarded=B,alighted=E,load=C))
                total+=sum(600*t+self.off[j]+D-self.p[k]['arrival_min']*600 for k in B)
            trips.append(dict(trip=i+1,departure=t,vehicle=old,predecessor=links,stops=st))
        links=sum(t['predecessor']is not None for t in trips);dev=trips[-1]['departure']-trips[0]['departure']-6*(self.n-1)
        value=self.wp*total+self.dp*dev-self.vp*links
        answer=dict(trips=trips,waiting_minutes=total/600,headway_deviation_minutes=dev,connections=links,objective_value=value/self.scale)
        test=sr.validate(self.data,answer)
        assert test['passed'],test
        return value,answer

def sparse(B,old,deadline):
    """DAG over occupied trips, eliminating all intervening empty buses.
    Between two occupied departures separated by g, first empty trip needs
    8 minutes (terminal separation), further empties need 7 each. No empty
    bus reaches an unserved rider's effective release. Every interval thus
    incurs at least g-7*(1+max_fill) additional minutes beyond the baseline.
    An optimal occupied departure is a release or <=8 after the previous
    occupied one. Otherwise advance it a minute; boarding stays unchanged,
    at most one filler is lost on the left and none on the right. A single
    rider's saving exceeds 7 minutes' marginal span price.
    """
    from bisect import bisect_right
    N=B.N;n=B.n;D=B.dp;W=B.wp;V=B.vp;R=B.rel;E=[B.ready[k] for k in B.ord]
    assert B.cap==2 and B.fleet>=9 and B.lmax>=1000 and 600*W>7*D and 8*D<600*W
    # A per-trip service bound: every boarded passenger adds <=11 ticks.
    # A bus with >=28 passengers would exceed the incumbent's total wait
    # even allowing all 36 possible boardings in one bus.
    base=D*(n-1)-V*(n-1)
    cutoff=ceildiv(old.numerator*B.scale,old.denominator)
    window=(cutoff-base)//W
    assert window>0
    for k in range(28,min(18*B.cap,N)+1):
        # bound stop-service shift by 36 * 11 ticks
        mincost=min(sum(max(0,v-396-e)for e in E[j+1-k:j+1])for j,v in enumerate(E)if j+1>=k)
        assert mincost>window,(k,mincost,window)
    # Suffix lower bound on excess waiting beyond rounding. Split into
    # clusters separated by >=7 minutes and drop all inter-cluster coupling.
    H=[0]*(N+1)
    for i in reversed(range(N)):
        j=i+1
        while j<N and R[j]-R[j-1]<7:j+=1
        @lru_cache(None)
        def relax(a,lo):
            if a==j:return 0
            costs=[]
            for t in sorted({max(lo,r)for r in R[a:j]}):
                b=bisect_right(R,t,a,j)
                costs.append(sum(600*t-e for e in E[a:b])+relax(b,t+7))
            return min(costs)
        H[i]=H[j]+relax(i,R[i])
    print('sparse budget',window/600,'ideal suffix wait',H[0]/600,flush=True)

    def search(rate):
        # states grouped by number actually served. The lower projection
        # permits arbitrary endpoint empty buses and ignores fleet links.
        buckets=[{}for _ in range(N+1)]
        parent={};root=(0,(),None,())
        buckets[0][root]=0
        total=0;reached=None;best=10**35
        for i in range(N):
            if i%40==0:
                print('DAG',i,'states',len(buckets[i]),'expanded',total,flush=True)
                if time.monotonic()>deadline-25:raise TimeoutError
            for st,obj in buckets[i].items():
                cursor,pending,prev,profile=st;total+=1
                event=R[cursor]if not pending else min(ceildiv(B.ready[k],600)for k in pending)
                lo=event if prev is None else max(event,prev+7)
                t=lo
                while True:
                    end=bisect_right(R,t,cursor)
                    # Any remaining ready passenger, boarded now or later,
                    # pays this minimum wait. No need to extend past cutoff.
                    must=sum(600*t-B.ready[k]for k in pending)+sum(600*t-e for e in E[cursor:end])
                    if obj+W*must+base>cutoff:break
                    other=W*H[end]
                    el=tuple(sorted(pending+tuple(B.ord[cursor:end])))
                    if len(el)>=28:break
                    rec=B.trip(el);rem,off,w,_=rec
                    if prev is None or t-prev>=B.gap(profile,off):
                        extra=0
                        if prev is not None:
                            gap=t-prev
                            fills=max(0,min((event-prev-2)//7,(gap-1-int(off[0][0]<0))//7-1))
                            extra=gap-7*(1+fills)
                            assert extra>=0
                        val=obj+W*(w+600*t*(len(el)-len(rem)))+rate*extra
                        j=end-len(rem)
                        lower=val+other+W*sum(max(0,600*(t+7)-B.ready[k])for k in rem)
                        if lower+base<=cutoff and lower<=best:
                            ns=(end,rem,t,off)
                            if val<buckets[j].get(ns,10**35):
                                buckets[j][ns]=val;parent[ns]=(st,rec)
                                if j==N and val<best:best=val;reached=ns
                    if prev is not None and t==prev+7:t+=1
                    elif end<N:t=R[end]
                    else:break
            buckets[i].clear()
        print('expanded',total,'reachable',bool(reached),flush=True)
        if reached is None:raise ValueError('No path below supplied comparison ceiling')
        path=[];k=reached
        while k!=root:
            p,rec=parent[k];path.append((k[2],rec,p));k=p
        return best,list(reversed(path))

    best,path=search(D)
    low9=best+base+8*V
    # For <=8 vehicles, the stronger pigeonhole span bound applies.
    f8=min(D*(B.span(m)-6*(n-1))-V*(n-m)for m in range(1,9))
    lo8=H[0]*W+f8
    if lo8<low9:lo8=search(0)[0]+f8
    low=min(low9,lo8,cutoff)
    line=[];empty=B.trip(())
    for t,rec,st in path:
        cursor,pending,prev,profile=st
        if prev is not None:
            event=R[cursor]if not pending else min(ceildiv(B.ready[k],600)for k in pending)
            fills=max(0,min((event-prev-2)//7,(t-prev-1-int(rec[1][0][0]<0))//7-1))
            for u in range(fills):line.append((prev+8+7*u,empty))
        line.append((t,rec))
    assert len(line)<=n
    while len(line)<n:
        t,rec=line[-1];line.append((t+(7 if rec==empty else 8),empty))
    plan=[(t,(i%9+1,i-9+1 if i>=9 else None),r) for i,(t,r) in enumerate(line)]
    value,answer=B.candidate(plan)
    assert low<=value
    return low,value,answer

def main():
    name,src,dest,budget=sys.argv[1:];deadline=time.monotonic()+float(budget)-5
    assert name.startswith('P0110-')
    B=Bus(json.loads(Path(src).read_bytes()))
    root=Path(__file__).resolve().parents[1]
    old=F(str(json.loads((root/'jobs.json').read_bytes())[name]['old']['upper_bound']))
    if B.n>=1000:lo,ub,answer=sparse(B,old,deadline)
    else:
        from dense110 import solve
        lo,ub,answer=solve(B,old,deadline)
    if answer is None:
        Path(dest).write_text(json.dumps(dict(lower_bound=str(F(lo,B.scale)),method='Projected exact scheduling graph lower certificate with sorted-release wait pruning.')))
        return
    print('bounds',lo/B.scale,ub/B.scale,flush=True)
    Path('candidate.json').write_text(json.dumps(answer,allow_nan=False))
    result=dict(lower_bound=str(F(lo,B.scale)),upper_bound=str(F(ub,B.scale)),exact_equality=bool(lo==ub),
                method='Compressed timetable DP on integer departure times, individual passenger queues and telescoping headway deviation. Original passenger and vehicle replay.')
    Path(dest).write_text(json.dumps(result,allow_nan=False))
if __name__=='__main__':main()



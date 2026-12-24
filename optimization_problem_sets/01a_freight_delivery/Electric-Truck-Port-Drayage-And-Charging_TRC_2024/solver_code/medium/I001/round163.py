"""P0163 fixed-depot one-way units: exact reduced-cost tour enumeration.

Each truck makes alternating complete rounds. A departure-to-last-arrival
duration includes all travel, charging and waiting periods minus one. Direct
travel minimizes time and energy in each direction for these data. The first
relaxation prices the jobs against a lower envelope of time-slot schedules.
Its arbitrary job prices are re-evaluated with integers from the original
JSON decimals. No LP basis, floating-point cutoff, or MIP gap is trusted.

The residual below a known feasible upper threshold limits extra rounds,
road detours and waits. For a fixed path, only the minimum number of charge
periods is needed: keep the first q, turning later charges into waits. After
period q the energy covers all remaining travel, and prior SOC is unchanged.
A wait can move right to just before the next charge, leaving that charge's
periods fixed, or disappear after the last charge. Deliveries never get
later. Thus pricing enumerates every potentially improving pattern up to
dominance, including actual shared-station occupancy for its full shift.
"""
import hashlib,itertools,json,math,os,sys,time
from collections import defaultdict,Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from typing import NamedTuple

def dump(path,obj):
    f=Path(path);q=f.with_name(f.name+'.tmp')
    q.write_text(json.dumps(obj,allow_nan=False,separators=(',',':')));q.replace(f)

def digest(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
INF=10**100
class Route(NamedTuple):
    charge:tuple             # occupied (node, period) pairs
    times:tuple              # loaded delivery periods
    cost:int                 # driver + energy
    reduced:int
    steps:tuple              # (tail, head, trip number, product rank, charge slots, travel start, travel end)

def hungarian(matrix):
    """Minimum-cost injection of n slots into m jobs, n <= m, exact integers."""
    n=len(matrix)
    if not n:return 0,()
    m=len(matrix[0]);assert m>=n
    u=[0]*(n+1);v=[0]*(m+1);p=[0]*(m+1);way=[0]*(m+1)
    for i in range(1,n+1):
        p[0]=i;j=0;lo=[INF]*(m+1);used=[False]*(m+1)
        while True:
            used[j]=True;a=p[j];delta=INF;b=0
            row=matrix[a-1]
            for k in range(1,m+1):
                if not used[k]:
                    c=row[k-1]-u[a]-v[k]
                    if c<lo[k]:lo[k]=c;way[k]=j
                    if lo[k]<delta:delta=lo[k];b=k
            assert delta<INF
            for k in range(m+1):
                if used[k]:u[p[k]]+=delta;v[k]-=delta
                else:lo[k]-=delta
            j=b
            if not p[j]:break
        while j:
            k=way[j];p[j]=p[k];j=k
    pick=[None]*n
    for j in range(1,m+1):
        if p[j]:pick[p[j]-1]=j-1
    val=-v[0]
    assert val==sum(matrix[i][j]for i,j in enumerate(pick))
    assert val==sum(u)+sum(v[1:]) and max(v[1:])<=0
    assert all(u[i+1]+v[j+1]<=x for i,r in enumerate(matrix)for j,x in enumerate(r))
    return val,tuple(pick)

class Pair:
    def __init__(self,d,vs,jobs,D,end):
        self.d=d;self.D=D;self.deadline=end
        h=vs[0]['designated_depot'];p=vs[0]['designated_port']
        self.h=h;self.p=p;self.vs=vs;self.jobs=jobs;self.N=len(jobs)
        self.dirs=[(h,p),(p,h)];self.l=int(jobs[0]['origin']==p)
        assert all((j['origin'],j['destination'])==self.dirs[self.l] and j['quantity']==1 for j in jobs)
        cp=d['cost_parameters'];self.driver=driver=int(D*cp['driver_cost_per_time_unit'])
        self.rate=rate=d['charging_parameters']['charging_rate_per_time_unit']
        self.H=d['time_horizon'];assert isinstance(rate,int)and rate>0
        self.tariff=tuple(int(rate*D*cp['charging_cost_per_energy_unit']*d['time_of_use_factors'][str(i)])for i in range(self.H))
        self.low=min(self.tariff)
        assert driver>0 and self.low>=0
        self.period=30 if all(x==self.tariff[i%30] for i,x in enumerate(self.tariff))else self.H
        self.capacity={n['id']:n['num_chargers'] if n['has_charging_station']else 0 for n in d['nodes']}
        self.edge={(e['from'],e['to']):e for e in d['edges']}
        assert len(self.edge)==len(d['edges'])
        assert all(isinstance(e[k],int)and e[k]>0 for e in d['edges'] for k in ('travel_time','energy_consumption_loaded','energy_consumption_empty'))
        self.duration=[];self.energy=[];self.paths={}
        for i,(a,b)in enumerate(self.dirs):
            def walk(pos):
                if pos[-1]==b:
                    yield pos;return
                for u,v in self.edge:
                    if pos[-1]==u and v not in pos:yield from walk(pos+(v,))
            for full in (False,True):
                key='energy_consumption_'+('loaded'if full else 'empty')
                direct=self.edge[a,b]
                paths=[]
                for seq in walk((a,)):
                    arcs=tuple((u,v,self.edge[u,v]['travel_time'],self.edge[u,v][key])for u,v in zip(seq,seq[1:]))
                    detour=sum(x[2]for x in arcs)-direct['travel_time']
                    assert sum(x[3]for x in arcs)>=direct[key]
                    assert detour>0 or len(arcs)==1
                    paths.append((detour,arcs))
                self.paths[i,full]=sorted(paths)
                if full==(i==self.l):self.duration.append(direct['travel_time']);self.energy.append(direct[key])
        self.dur=sum(self.duration);self.unit=sum(self.energy)
        self.tardy=[tuple(int(D*j['penalty_per_time_unit'])*max(0,t-j['expected_delivery_time'])for j in jobs)for t in range(self.H)]
        assert all(isinstance(j['expected_delivery_time'],int) and j['penalty_per_time_unit']>=0 for j in jobs)
        for v in vs:
            assert v['initial_location']==h and 0<=v['initial_energy']<=v['battery_capacity']
            assert isinstance(v['battery_capacity'],int)
            # All changes are integers. No feasibility choice depends on a
            # floating boundary in the replay validator.
            soc=F(v['initial_energy'])
            assert soc.denominator==1 or min(soc%1,1-soc%1)>F(1,10**7)
    def check(self):
        if time.monotonic()>self.deadline:raise TimeoutError
    def profile(self,v,k):
        init=math.floor(v['initial_energy']);rate=self.rate
        avail=v['available_from'];end=min(self.H,v['driver_shift_end'])
        def need(q):return max(0,(q-init+rate-1)//rate)
        nq=need(k*self.unit);total=k*self.dur+nq
        if avail+total>end:return
        a=sum(self.duration[:self.l+1]);b=sum(self.energy[:self.l+1])
        earliest=tuple(avail+i*self.dur+a-1+need(i*self.unit+b)for i in range(k))
        base=self.driver*(total-1)+nq*self.low
        return earliest,base,nq,total
    def envelope(self,v):
        yield (),0
        for k in range(1,self.N+1):
            x=self.profile(v,k)
            if x is None:break
            earliest,base,nq,total=x
            if k>3 or not nq:
                yield earliest,base;continue
            # A longer path, an extra charge or any wait incurs at least
            # a whole driver period. Otherwise direct rounds are forced.
            yield earliest,base+self.driver
            begin=v['available_from'];end=min(self.H,v['driver_shift_end'])
            init=F(v['initial_energy']);cap=v['battery_capacity']
            def timing(i,t,soc,q,cost,slots):
                if cost>=base+self.driver:return
                if i==2*k:
                    if not q:yield slots,cost
                    return
                for r in range(q+1 if i else 1):
                    before=soc+self.rate*r
                    if before>cap:break
                    if before<self.energy[i%2]:continue
                    arrival=t+r+self.duration[i%2]
                    fees=sum(self.tariff[t:t+r])
                    yield from timing(i+1,arrival,before-self.energy[i%2],q-r,cost+fees-r*self.low,
                                      slots+((arrival-1,)if i%2==self.l else ()))
            # Period shifts are allowed only for this relaxation, as all
            # charger capacities are relaxed here.
            column={}
            for t in range(begin,min(end-total+1,begin+self.period)):
                for slots,cost in timing(0,t,init,nq,base,()):column[slots]=min(column.get(slots,INF),cost)
            retained=[]
            for slots,cost in sorted(column.items()):
                if any(c<=cost and all(a<=b for a,b in zip(ts,slots))for ts,c in retained):continue
                retained.append((slots,cost));yield slots,cost
    def price(self,replay=None):
        choices=[list(self.envelope(v))for v in self.vs]
        if replay is None:
            import numpy as np
            from scipy.optimize import linprog
            from scipy.sparse import coo_matrix
            T=sorted({t for cols in choices for slot,c in cols for t in slot})
            pos={t:self.N+i for i,t in enumerate(T)}
            i=[];j=[];a=[];obj=[]
            M=self.N+len(T)
            for vi,cols in enumerate(choices):
                for slot,c in cols:
                    z=len(obj);obj.append(c/self.D);i.append(M+vi);j.append(z);a.append(1.)
                    for t in slot:i.append(pos[t]);j.append(z);a.append(-1.)
            for t in T:
                for u,c in enumerate(self.tardy[t]):
                    z=len(obj);obj.append(c/self.D);i.extend([u,pos[t]]);j.extend([z,z]);a.extend([1.,1.])
            A=coo_matrix((a,(i,j)),shape=(M+len(self.vs),len(obj))).tocsr()
            ans=linprog(obj,A_ub=A[M:],b_ub=np.ones(len(self.vs)),A_eq=A[:M],b_eq=np.r_[np.ones(self.N),np.zeros(len(T))],method='highs')
            assert ans.success
            self.pi=tuple(round(float(p)*self.D) for p in ans.eqlin.marginals[:self.N])
        else:
            assert replay['depot']==self.h and replay['port']==self.p
            self.pi=tuple(replay['prices']);assert len(self.pi)==self.N and all(type(x)is int for x in self.pi)
        self.shadow=tuple(min(x-p for x,p in zip(row,self.pi)) for row in self.tardy)
        assert all(a<=b for a,b in zip(self.shadow,self.shadow[1:]))
        self.surplus=tuple(tuple(x-p-s for x,p in zip(row,self.pi))for row,s in zip(self.tardy,self.shadow))
        self.mu=tuple(min(c+sum(self.shadow[t]for t in ts)for ts,c in cols) for cols in choices)
        self.floor=sum(self.pi)+sum(self.mu)
        self.proof=dict(depot=self.h,port=self.p,prices=self.pi,truck_residuals=self.mu,lower=self.floor)
        return self.floor
    def routes(self,vi,budget):
        v=self.vs[vi];mu=self.mu[vi];avail=v['available_from'];end=min(self.H,v['driver_shift_end'])
        init=F(v['initial_energy']);rate=self.rate;limit=v['battery_capacity']
        out={}
        def accept(occ,times,cost,steps):
            red=cost+sum(self.shadow[t]for t in times)-mu
            assert red>=0
            key=(times,occ)
            if red<=budget and (key not in out or red<out[key].reduced):
                out[key]=Route(occ,times,cost,red,steps)
        accept((),(),0,())
        def path_sets(k,slack):
            for rounds in range(k,k+slack//self.dur+1):
                for chosen in itertools.combinations(range(rounds),k):
                    ranks={2*h+self.l:r for r,h in enumerate(chosen)}
                    def extend(trip,left,seq):
                        if trip==2*rounds:yield seq;return
                        rank=ranks.get(trip,-1)
                        for extra,arcs in self.paths[trip%2,rank>=0]:
                            if extra>left:break
                            ext=tuple((u,w,dt,energy,trip,rank,rank>=0 and i==len(arcs)-1)
                                      for i,(u,w,dt,energy)in enumerate(arcs))
                            yield from extend(trip+1,left-extra,seq+ext)
                    yield from extend(0,slack-(rounds-k)*self.dur,())
        def plans(path):
            self.check();elapsed=consumed=0;offsets=[]
            for tail,head,dt,inc,trip,rank,deliver in path:
                elapsed+=dt;consumed+=inc
                q=max(0,math.ceil((consumed-init)/rate))
                if deliver:offsets.append(elapsed+q-1)
            total=elapsed+q;fixed=self.driver*(total-1)+q*self.low
            if avail+total>end:return
            # The base includes the minimum total charges of this path.
            # Additional actual fees and actual delays are nonnegative.
            def advance(a,t,soc,left,fee,wait,occ,slots,steps,red):
                if a==len(path):
                    assert left==0
                    accept(occ,slots,fixed+fee+self.driver*wait,steps);return
                u,w,dt,energy,trip,rank,deliver=path[a]
                maximum=min(left,math.floor((limit-soc)/rate)) if a and self.capacity[u]>0 else 0
                for count in range(maximum+1):
                    after=soc+rate*count-energy
                    if after<0:continue
                    # All useful waits precede a charge; no initial wait.
                    top=min(end-start-total-wait,(budget-red)//self.driver)if count else 0
                    for delay in range(top+1):
                        plug=t+delay;move=plug+count;arrive=move+dt
                        if arrive>end:break
                        delta=sum(self.tariff[plug:move])-count*self.low
                        residual=red+delay*self.driver+delta
                        if deliver:
                            assert rank==len(slots)
                            residual+=self.shadow[arrive-1]-self.shadow[start+offsets[rank]]
                        if residual>budget:continue
                        charge=tuple((u,x)for x in range(plug,move))
                        entry=(u,w,trip,rank,count,move,arrive)
                        advance(a+1,arrive,after,left-count,fee+delta,wait+delay,
                                occ+charge,slots+((arrive-1,)if deliver else ()),steps+(entry,),residual)
            for start in range(avail,(end-total+1)if q else avail+1):
                red=fixed+sum(self.shadow[start+t]for t in offsets)-mu
                if red>budget:break
                advance(0,start,init,q,0,0,(),(),(),red)
        for k in range(1,self.N+1):
            prof=self.profile(v,k)
            if prof is None:break
            times,base,nq,total=prof
            slack=(budget+mu-base-sum(self.shadow[t]for t in times))//self.driver
            if slack<0:continue
            # If the direct rounds need no charge, earliest direct departure
            # dominates every route serving the same count with this truck.
            for path in path_sets(k,slack if nq else 0):plans(path)
        return tuple(sorted(out.values(),key=lambda p:(p.reduced,p.times,p.charge,p.steps)))
    def exact(self,budget):
        assert budget>=0
        menu=[self.routes(i,budget)for i in range(len(self.vs))]
        sizes=[len(x)for x in menu]
        print('pair',self.h,self.p,'lower',str(F(self.floor,self.D)),'menu',sizes,flush=True)
        assert all(sizes),'No vehicle route survives, check the external threshold.'
        seq=sorted(range(len(menu)),key=lambda i:(len(menu[i]),min(x.times or (self.H,)for x in menu[i])))
        m=len(menu);n=self.N;future=[set()for _ in range(m+1)]
        suffix=[[INF]*(n+1)for _ in range(m+1)];suffix[m][0]=0
        for i in reversed(range(m)):
            future[i]=future[i+1].copy()
            for opt in menu[seq[i]]:
                future[i].update(opt.charge);k=len(opt.times)
                for h in range(n-k+1):
                    suffix[i][k+h]=min(suffix[i][k+h],opt.reduced+suffix[i+1][h])
        @lru_cache(50000)
        def assignment(times):
            return hungarian([self.surplus[t]for t in times])
        states={};nodes=0;limit=budget+1;best=None;occupied=Counter()
        def visit(i,slots,excess,picked):
            nonlocal best,limit,nodes
            nodes+=1
            if nodes%512==0:self.check()
            rem=n-len(slots)
            if rem<0 or excess+suffix[i][rem]>=limit:return
            key=(i,slots,tuple(sorted((k,v)for k,v in occupied.items()if v and k in future[i])))
            if states.get(key,INF)<=excess:return
            if len(states)<350000:states[key]=excess
            penalty,job=assignment(slots)
            # Dropping all unselected slots relaxes the all-different
            # assignment. Future slot surpluses cannot be negative.
            if excess+suffix[i][rem]+penalty>=limit:return
            if i==m:
                assert rem==0
                limit=excess+penalty;best=dict(zip(seq,picked))
                print('new complete pattern',str(F(self.floor+limit,self.D)),flush=True);return
            for r in menu[seq[i]]:
                if excess+r.reduced>=limit:break
                k=len(r.times)
                if k>rem or excess+r.reduced+suffix[i+1][rem-k]+penalty>=limit:continue
                if any(occupied[c]>=self.capacity[c[0]]for c in r.charge):continue
                occupied.update(r.charge)
                visit(i+1,tuple(sorted(slots+r.times)),excess+r.reduced,picked+(r,))
                occupied.subtract(r.charge)
        visit(0,(),0,())
        assert best is not None, 'External threshold below all replayable schedules'
        index=sorted((t,i,a)for i,r in best.items()for a,t in enumerate(r.times))
        _,perm=assignment(tuple(t for t,i,a in index))
        product={(i,a):j for (t,i,a),j in zip(index,perm)}
        score=sum(r.cost for r in best.values())+sum(self.tardy[t][j]for (t,i,a),j in zip(index,perm))
        assert score==self.floor+limit
        self.proof.update(option_counts=sizes,search_nodes=nodes,minimum=score,
                          option_digest=hashlib.sha256(repr(menu).encode()).hexdigest())
        return score,{v['id']:self.plan(v,i,best[i],product) for i,v in enumerate(self.vs)}
    def plan(self,v,i,r,product):
        soc=F(v['initial_energy']);trips=[];events=[];time0=None
        for u,w,trip,rank,count,move,arrive in r.steps:
            if time0 is not None:
                plug=move-count;assert plug>=time0
                if plug>time0:events.append(dict(kind='wait',node=u,start=time0,end=plug))
                if count:
                    after=soc+self.rate*count;assert after<=v['battery_capacity']
                    events.append(dict(kind='charge',node=u,start=plug,end=move,trip=trips[-1]['trip'],
                                       energy_before=float(soc),energy_after=float(after)))
                    soc=after
            if trip==len(trips):
                job=self.jobs[product[i,rank]]['id']+'_1'if rank>=0 else None
                trips.append(dict(trip=trip,path=[u],departure_period=move,job=job))
            t=trips[-1];t['path'].append(w);t['arrival_period']=arrive-1
            after=soc-self.edge[u,w]['energy_consumption_'+('loaded'if rank>=0 else 'empty')]
            assert after>=0
            events.append(dict(kind='travel',trip=trip,loaded=rank>=0,start=move,end=arrive,
                  energy_before=float(soc),energy_after=float(after),to=w,**{'from':u}))
            soc=after;time0=arrive
        return dict(vehicle=v['id'],unused=not bool(trips),trips=trips,events=events)

def recost(d,plans,D):
    cost=0;demands={j['id']+'_1':j for j in d['transport_demands']}
    cp=d['cost_parameters'];rate=d['charging_parameters']['charging_rate_per_time_unit']
    served=set()
    for route in plans.values():
        if route['unused']:continue
        trips=route['trips']
        cost+=(trips[-1]['arrival_period']-trips[0]['departure_period'])*cp['driver_cost_per_time_unit']
        for trip in trips:
            key=trip['job']
            if key:
                assert key not in served;served.add(key)
                j=demands[key]
                cost+=j['penalty_per_time_unit']*max(0,trip['arrival_period']-j['expected_delivery_time'])
        for e in route['events']:
            if e['kind']=='charge':
                cost+=sum(d['time_of_use_factors'][str(t)] for t in range(e['start'],e['end']))*cp['charging_cost_per_energy_unit']*rate
    assert served==set(demands) and (D*cost)%1==0
    return int(D*cost)

def solve(src,old,end,proof=None):
    import solver_repaired as sr
    raw=json.loads(src.read_bytes(),parse_float=F);data=json.loads(src.read_bytes())
    demands=raw['transport_demands'];assert len({j['id']for j in demands})==len(demands)
    cp=raw['cost_parameters']
    # Every cost, including the full decimal spelling of each tardiness
    # rate, is a multiple of 1/D. The previous upper is only a search
    # threshold: a new candidate must actually meet the threshold.
    D=math.lcm(*(F(z).denominator for z in
         [cp['driver_cost_per_time_unit'],*[j['penalty_per_time_unit']for j in demands],
          *[z*cp['charging_cost_per_energy_unit'] for z in raw['time_of_use_factors'].values()]]))
    cap=math.ceil((F(str(old['upper_bound']))+F(1,1000))*D)
    groups=defaultdict(list)
    for v in raw['vehicles']:groups[v['designated_depot'],v['designated_port']].append(v)
    assert not set(groups).intersection((v,u)for u,v in groups)
    pairs=[]
    for (u,v),vs in groups.items():
        jobs=[j for j in demands if {j['origin'],j['destination']}=={u,v}]
        assert jobs
        pairs.append(Pair(raw,vs,jobs,D,end))
    assert sum(g.N for g in pairs)==len(demands)
    lower=sum(pair.price(None if proof is None else proof['pairs'][i])for i,pair in enumerate(pairs))
    allowance=cap-lower
    print('integer price scale',D,'threshold',str(F(cap,D)),'dual',str(F(lower,D)),flush=True)
    assert allowance>=0
    total=0;selected={}
    for pair in pairs:
        cost,plans=pair.exact(allowance)
        assert cost>=pair.floor
        total+=cost;selected.update(plans)
    assert lower<=total<=cap
    if data.get('charging_grid_encoding'):
        assert sr.charging_decisions(data,selected,store=True)['passed']
    assert recost(raw,selected,D)==total
    exact=F(total,D)
    witness=dict(plans=selected,objective=float(exact))
    verified=sr.validate(data,witness)
    assert verified['passed'] and abs(verified['objective_recomputed']-float(exact))<1e-7,verified
    certificate=dict(input_sha256=digest(src),scale=D,threshold=cap,dual=lower,
                     pairs=json.loads(json.dumps([g.proof for g in pairs])),integer_optimum=total)
    if proof is not None:assert certificate==proof
    return exact,witness,verified,certificate

def main():
    root=Path(os.getenv('OR_ROOT','.'))
    name='P0163-medium';j=json.loads((root/'jobs.json').read_bytes())[name]
    check=len(sys.argv)==3 and sys.argv[1]=='--verify'
    if check:
        folder=Path(sys.argv[2])
        src=root/'repo'/j['path']/'instance.json'
        sys.path.insert(0,str(root/'repo'/j['prefix']/'solver_code'))
        proof=json.loads((folder/'round-certificate.json').read_bytes())
        end=time.monotonic()+800
    else:
        case,path,dest,seconds=sys.argv[1:];assert case==name
        src=Path(path);proof=None
        end=min(float(os.getenv('OR_UNTIL','inf')),time.monotonic()+float(seconds))-10
    assert digest(src)==j['sha'][0] and j['old']['sense']=='min'
    exact,w,validation,cert=solve(src,j['old'],end,proof)
    if check:
        assert w==json.loads((folder/'candidate.json').read_bytes())
        result=json.loads((folder/'result.json').read_bytes())
        assert F(result['lower_bound'])==F(result['upper_bound'])==exact
        print(exact);return
    assert F(str(j['old']['lower_bound']))<=exact
    dump('candidate.json',w);dump('validation.json',validation);dump('round-certificate.json',cert)
    dump(dest,dict(lower_bound=str(exact),upper_bound=str(exact),exact_equality=True,
        method='Complete reduced-cost truck route enumeration including charge slots and road paths. Integer job assignment and full shift replay.',
        instance_sha256=digest(src),certificate_sha256=digest('round-certificate.json')))
if __name__=='__main__':main()


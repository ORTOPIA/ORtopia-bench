"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0092-I-TFL-VICTORIA-OXFORDCIRCUS-20231002') != 'P0092-I-TFL-VICTORIA-OXFORDCIRCUS-20231002':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (FileNotFoundError) as exc:
        return {"passed": None, "category": "missing_artifact", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical decision constraints",
            "optimality_checked": False, "value": score}


import os
from pathlib import Path
import bisect,collections,csv,gzip,hashlib,json,math,time
import numpy as np
def evaluate(cfg,sol):
    p=Path(os.environ.get("ORTOPIA_EMPIRICAL_DIR","."))
    for name,digest in {'paper-operating-inputs.json': '755d9c15d79a8c8b2fb43fb4e0a5f57b3c363e5182b840198bdc00c3a27c2973', 'reference-traces.json': '18d791a7bd5650c25535a30c872f9fb9a6d6d3f1f2e25e3e906f73ce0912393e', 'station-periods.json': '87dea362b5fb8fedc05dcfdd9b20139aa6d601597aa18a0fe2e626d092935b37', 'vic-monday-od.csv.gz': 'df0e5c9bb84842136f60b5fd8a8beb3ad803c55a5ec710983ec04b291623340b'}.items():
        if hashlib.sha256((p/name).read_bytes()).hexdigest()!=digest:
            raise FileNotFoundError("The operating input does not match this timetable")
    def read(n):return json.loads((p/n).read_bytes())
    pars=read("paper-operating-inputs.json")
    mp=read("station-periods.json")
    ref=read("reference-traces.json")
    T,E=cfg['closure_seconds']; cut=cfg['cut_stations'];term=[0,15];H=set(range(100,501,50))
    assert [len(x) for x in ref]==[171,180]
    assert cfg['side_trainsets']==[4,9] and sum(cfg['side_trainsets'])+cfg['other_registered_unavailable']==47
    assert cfg['initial_fleet']==sol['initial_fleet'] and cfg['initial_earliest_boundary_s']==sol['initial_earliest_boundary_s']
    ranks={b[0]:n for n,b in enumerate(mp['stations'])}
    vold=np.zeros((105,2,16,16));rows=0
    raw=gzip.decompress((p/'vic-monday-od.csv.gz').read_bytes());assert hashlib.sha256(raw).hexdigest()=='65deee55dfec542969be7c626494b96acc8958efd873b2abfc8d5e488d799ec1'
    for x in csv.DictReader(raw.decode('utf-8-sig').splitlines()):
        o,d=ranks[x['mode_mnlc_o']],ranks[x['mode_mnlc_d']]
        assert x['line']=='_VIC' and d!=o and float(x['vol'])>=0
        tm=mp['periods'][x['qhr_o']][:4];quarter=int(tm[:2])*4+int(tm[2:])//15;vold[quarter,int(o<d),o,d]+=float(x['vol'])
        rows+=1
    alljobs=sol['jobs']+sol['post_termination_continuation'];J=sol['jobs'];tagged=set(j['id'] for j in J);assert len(set(j['id'] for j in alljobs))==len(alljobs)
    assert all(j['phase']=='regular' for j in alljobs[len(J):])
    def track(a,b):
        sign=1 if a<b else -1
        return list(range(a,b+sign,sign))
    through=[track(15,0),track(0,15)]
    endjobs=[max([j for j in J if j['agent']==rr],key=lambda j:j['eta']) for rr in range(2)]
    references=[]
    for rr,final in enumerate(endjobs):
        w=[j for j in ref[rr] if j['times']==final['times']]; assert final['path']==through[rr] and len(w)==1;references.append(w[0])
    arcs=[[b-a for a,b in zip(x['times'],x['times'][1:])] for x in references]
    def geom(pp,t):
        ts=[t]
        for o,d in zip(pp,pp[1:]):
            if o==d:delta=205
            elif d>o:delta=arcs[1][o]
            else:delta=arcs[0][15-o]
            ts.append(ts[-1]+delta)
        return ts
    def dirs(j):
        rr=j['agent']
        if j['phase']!='loop':return [rr]*len(j['path'])
        a=j['path'].index(cut[rr]);return [1-rr]*(a+1)+[rr]*(len(j['path'])-a-1)
    platform=collections.defaultdict(list);turns=[[],[]];chains=collections.defaultdict(list);terminal=[[],[]]
    for rr,vs in enumerate(cfg['initial_fleet']):
        phase,h=cfg['initial_cycle_offset_and_headway'][rr]
        pp=track(term[rr],cut[rr]);back=pp[::-1];pref=geom(pp,0)[-1]+205;ret=geom(back,0)[-1];n=cfg['side_trainsets'][rr]
        assert n*h>=pref+ret+180
        assert len(vs)==n
        for k,v in enumerate(vs):
            eta=T+phase+k*h;fprior=eta-n*h;assert v['preceding_eta']==fprior<T and v['return_eta']==eta
            ready=fprior+ret+180;assert ready==v['earliest_terminal_ready']
            pprev=geom(back,fprior)
            terminal[rr].append((pprev[-1],1,v['vehicle']))
            for i,(o,t) in enumerate(zip(back,pprev)):
                if t>=T:platform[rr,o].append(t)
            assert v['initial_return']==(eta-pref<T)
            if v['initial_return']:
                tpre=geom(pp,eta-pref);assert tpre[-1]+205==eta
                terminal[rr].append((tpre[0],-1,v['vehicle']))
                for o,t in zip(pp,tpre):
                    if t>=T:platform[1-rr,o].append(t)
    for rr in range(2):
        subset=sorted((j for j in alljobs if j['agent']==rr),key=lambda j:j['eta'])
        last=T-100;bars=cfg['initial_earliest_boundary_s'][rr];np_=0;previous_phase=0
        for j in subset:
            phase=j['phase'];num={'partial':0,'loop':1,'regular':2}[phase]
            assert num>=previous_phase;previous_phase=num;ts=j['times'];pp=j['path'];eta=j['eta']
            assert eta-last in H;h=eta-last;last=eta
            assert j['id'] in tagged or eta>endjobs[rr]['eta'];assert geom(pp,ts[0])==ts
            if phase=='partial':
                assert pp==track(cut[rr],term[rr]);assert eta==ts[0];k=np_;np_+=1
                assert eta>=bars[k]+205 and (k==0 or eta>=bars[k-1]+385) and eta<=bars[-1]+705-(len(bars)-k)*100
                v=cfg['initial_fleet'][rr][k];assert v['initial_return'] and j['vehicle']==v['vehicle']
            elif phase=='loop':
                sub=track(term[rr],cut[rr]);assert pp==sub+sub[::-1] and ts[len(sub)]==eta and h>=180 and eta-205<E
            else:
                assert pp==through[rr] and ts[pp.index(cut[rr])]==eta and eta-205>=E
                assert all(t>=E for a,b,t in zip(pp,pp[1:],ts) if min(a,b) in range(cut[0],cut[1]))
            if phase!='regular':turns[rr].append((eta-205,eta-25))
            if phase!='partial':terminal[1-rr if phase=='regular' else rr].append((ts[0],-1,j['vehicle']))
            terminal[rr].append((ts[-1],1,j['vehicle']))
            chains[j['vehicle']].append(j)
            for r,o,t in zip(dirs(j),pp,ts):platform[r,o].append(t)
        assert np_==len(bars)
    peak=[]
    for rr in range(2):
        assert all(a[1]<=b[0] for a,b in zip(sorted(turns[rr]),sorted(turns[rr])[1:]))
        arr=sorted(terminal[rr]);present=set();high=0;end=max(j['times'][-1] for j in J)
        for t,event,name in arr:
            if t>end:break
            if event>0:assert name not in present;present.add(name)
            else:assert name in present;present.remove(name)
            if t>=T:high=max(high,len(present))
        assert high<=2;peak.append(high)
    minhead=min(b-a for group in platform.values() for a,b in zip(sorted(group),sorted(group)[1:]))
    assert minhead>=100
    for name,jobs in chains.items():
        rr,k=map(int,name.split('-'));v=cfg['initial_fleet'][rr][k];jj=sorted(jobs,key=lambda j:j['times'][0])
        if not v['initial_return']:assert jj[0]['path'][0]==term[rr] and jj[0]['times'][0]>=v['earliest_terminal_ready']
        for a,b in zip(jj,jj[1:]):assert a['path'][-1]==b['path'][0] and a['times'][-1]+180<=b['times'][0]
    # Independently replay the native FIFO release for every scored vehicle departure.
    import heapq
    available=[[],[]]
    for rr,vs in enumerate(cfg['initial_fleet']):
        for v in vs:
            if not v['initial_return']:heapq.heappush(available[rr],(v['earliest_terminal_ready'],v['vehicle']))
    for j in sorted(J,key=lambda x:(x['times'][0],x['phase'],x['agent'])):
        r=j['agent'];ph=j['phase']
        if ph!='partial':
            side=1-r if ph=='regular' else r
            ready,vehicle=heapq.heappop(available[side])
            assert ready<=j['times'][0] and vehicle==j['vehicle']
        heapq.heappush(available[r],(j['times'][-1]+180,j['vehicle']))
    # Independent queue integration splits each interval at all quarter-hour and outage
    # boundaries. It does not import the construction solver or its cumulative sums.
    pax=pars['cost']['cost_parameters'];mass=pars['cost']['mass_parameters']
    origstart=min(j['times'][0] for g in ref for j in g)
    blocked=np.fromfunction(lambda o,d:~(((o<=4)&(d<=4))|((o>=7)&(d>=7))),(16,16),dtype=int)
    def evolve(jj,normal=True,stop=None,initial=None):
        tstart=origstart if normal else T
        q=np.zeros((2,16,16)) if normal else initial.copy()
        clock=np.full((2,16),tstart);on={j['id']:np.zeros(16) for j in jj};events=[]
        for j in jj:
            for o,t,r,k in zip(j['path'],j['times'],dirs(j),range(len(j['path']))):
                if t>=tstart and (stop is None or t<=stop):events.append((t,r,o,j['id'],k,j))
        duration=energy=business=board=al=peakload=0.;terminalleft={};scanned=0;it=0
        def integrate(t,r,o):
            nonlocal duration,it
            t0=clock[r,o];old=q[r,o]
            while t0<t:
                en=min(t,900*(t0//900+1))
                if not normal:
                    if t0<T<en:en=T
                    if t0<E<en:en=E
                rate=vold[t0//900,r,o]/900
                if not normal and T<=t0<E:rate=np.where(blocked[o],0.,rate)
                dt=en-t0;inc=dt*rate;duration+=dt*(old+inc/2).sum();old+=inc;t0=en;it+=1
            clock[r,o]=t
        for t,r,o,jid,k,j in sorted(events,key=lambda e:e[:5]):
            integrate(t,r,o);load=on[jid];al+=load[o];load[o]=0.;qv=q[r,o];sgn=1 if r else -1
            legal=np.array([d in j['path'][k+1:] and (d-o)*sgn>0 for d in range(16)])
            desired=np.where(legal,qv,0.);total=desired.sum();frac=min(1.,(1128-load.sum())/total) if total>0 else 0.
            pickup=desired*frac;load+=pickup;qv-=pickup;board+=pickup.sum();peakload=max(peakload,load.sum());assert np.min(qv)>-1e-7 and load.sum()<=1128+1e-7
            terminalleft[jid,o]=qv.sum();scanned+=1
            if k+1<len(j['path']) and j['path'][k+1]!=o:
                link=min(o,j['path'][k+1]);energy+=pax['energy_price_gbp_per_kwh']*pars['energy_kwh_per_ton'][link]*(mass['train_tare_mass_metric_tons']+mass['passenger_with_belongings_metric_tons']*load.sum())
                business+=pax['distance_based_operating_cost_gbp_per_m']*pars['distance_m'][link]+pax['time_based_operating_cost_gbp_per_s']*(j['times'][k+1]-t)
        business+=pax['short_turning_cost_gbp_per_train']*sum(j['phase']!='regular' for j in jj)
        if stop is not None:
            for r in range(2):
                for o in range(16):integrate(stop,r,o)
        return q,terminalleft,dict(waiting_seconds=float(duration),operations=float(business),energy=float(energy),cost=float(business+energy+duration*pax['passenger_waiting_time_gbp_per_h']/3600),boarded=float(board),alighted=float(al),peak_load=float(peakload),residual_onboard=float(sum(q.sum() for q in on.values()))),scanned,it
    baseline=[]
    for rr,g in enumerate(ref):
        for k,x in enumerate(g):baseline.append({'agent':rr,'phase':'regular','id':(1000+k+10000*rr),'path':through[rr],'times':x['times']})
    q0=evolve(baseline,True,T)[0];norm=evolve(baseline)[1];_,qf,res,vis,integ=evolve(J,False,initial=q0)
    assert max(abs(res[k]-v) for k,v in sol['result'].items())<1e-5 and abs(res['boarded']-res['alighted'])<1e-6
    rec=[]
    for r,j in enumerate(endjobs):
        b=next(x for x in baseline if x['agent']==r and x['times']==j['times'])
        diff=max(qf[j['id'],o]-norm[b['id'],o] for o in range(16));assert diff<1e-6
        rec.append({'direction':r,'train':references[r]['train'],'trip':references[r]['trip'],'printed_WTT_page':references[r]['page'],'all_16_clocks_equal':True,'max_queue_excess':float(diff)})
    return res['cost']

"""Execute the printed finite dispatch and relocation policy, retaining every physical event."""
import argparse
from copy import deepcopy
from fractions import Fraction as F
import heapq
import itertools
import json
import math
from pathlib import Path
import sys
from collections import defaultdict

from relocation import best_relocation, reserved_units, parked_representatives, fleet_optimum
from intensity_roots import ensure_positive_root


class World:
    def __init__(self,d,sign,minimum_w):
        self.d=d;self.sign=sign;self.wmin=minimum_w;self.t=F(0);self.h=0
        gr=d['graph'];self.nodes=gr['nodes'];self.xy={k:F(x['xy'][0]) for k,x in self.nodes.items()}
        self.dir=list(map(F,gr['road_time_per_unit_right_left']));self.walk=F(gr['walk_time_multiplier'])
        self.trains={(s['entry'],s['exit']):s for s in d['transit']}
        if 'rho_root_enclosures' in d['queue']:
            for limit,row in zip(d['relocation']['limits'],d['queue']['rho_root_enclosures']):
                assert len(row)==limit
                for m,pair in enumerate(row,1):
                    assert tuple(map(F,pair))==ensure_positive_root(m,d['queue']['b'],F(d['queue']['eta']))
        self.delta=F(d['policy']['delta']);self.nowhere=F(10)**60
        self.fleet={v['id']:{'id':v['id'],'x':self.xy[v['location']],'jobs':{},'aboard':set(),'route':[],'relocating':None} for v in d['fleet']}
        self.gamma=F(d['dispatch']['gamma']);self.beta=F(d['dispatch']['beta']);self.cap=d['passenger_capacity']
        self.radius=F(d['dispatch']['nearby_road_time']);self.heap=[];self.seq=itertools.count()
        self.queue=[];self.log=[];self.moves=[];self.operations=[];self.rail=[];self.project={};self.finished={};self.alloc={};self.od={};self.halt=None
        for item in d['demand']['events']:
            self.push(F(item['arrival']),'new',dict(item,root=item['id']))
        self.bybin=defaultdict(lambda:[{'at':[],'served':[]} for _ in range(2)])
        for block in d['history']:
            b=math.floor(F(block['start'])/self.delta)
            for job in block['trips']:
                z=self.nodes[job['origin']]['zone']
                self.bybin[b][z]['at'].append(self.xy[job['origin']])
                self.bybin[b][z]['served'].append(F(job['dropoff'])-F(job['pickup']))

    def push(self,t,kind,data):heapq.heappush(self.heap,(t,next(self.seq),kind,data))
    def road(self,a,b):return abs(b-a)*self.dir[int(b<a)]
    def zone(self,x):return min(range(2),key=lambda z:(abs(x-self.xy[self.d['graph']['home'][z]]),z))
    def trip(self,a,b):return self.road(self.xy[a],self.xy[b])
    def train(self,a,b,ready):
        s=self.trains[a,b];h=F(s['headway']);phase=F(s['phase'])
        departure=phase+max(0,math.ceil((ready-phase)/h))*h
        return departure,departure+F(s['in_train']),h/2+F(s['in_train'])

    def times(self,v,jobs,route,partial=False):
        x=v['x'];t=self.t;aboard=set(v['aboard']);picked={};dropped={};passenger=F(0)
        for j,action in route:
            job=jobs[j];y=self.xy[job['o'] if action=='p' else job['d']]
            t+=self.road(x,y);x=y
            if action=='p':
                if j in aboard or len(aboard)>=self.cap:return None
                t=max(t,job.get('ready',job['requested']))
                aboard.add(j);picked[j]=t
            elif j in aboard:
                aboard.remove(j);dropped[j]=t;passenger+=t-job['requested']
            elif not partial:return None
        if aboard:return None
        length=t-self.t;cost=self.gamma*length+(1-self.gamma)*(self.beta*length**2+passenger)
        return (cost,length,picked,dropped)

    def route(self,v,jobs):
        # Exact shortest open Hamiltonian route on this directed line: visit
        # the two extreme drop-off points in either order, taking points on
        # first passage. Resolve ties deterministically by stop identifier.
        p=v['x'];left=sorted((j for j in jobs if self.xy[jobs[j]['d']]<p),key=lambda j:(-self.xy[jobs[j]['d']],j))
        right=sorted((j for j in jobs if self.xy[jobs[j]['d']]>=p),key=lambda j:(self.xy[jobs[j]['d']],j))
        alternatives=[]
        for order in (left+right,right+left):
            seq=[(j,'d') for j in order];r=self.times(v,jobs,seq,True)
            if r is not None:alternatives.append((r[1],seq))
        if not alternatives:return None
        _,route=min(alternatives)
        for j in sorted(set(jobs)-v['aboard'],key=lambda k:(jobs[k]['requested'],k)):
            end=route.index((j,'d'));choices=[]
            for k in range(end+1):
                candidate=route[:k]+[(j,'p')]+route[k:];r=self.times(v,jobs,candidate,True)
                if r is not None:choices.append((r[1],r[0],candidate))
            if not choices:return None
            route=min(choices)[2]
        # Feasible 2-opt refinements to improve routing distance, then the
        # passenger part of the source cost at equal distance.
        while True:
            r=self.times(v,jobs,route);assert r is not None
            best=(r[1],r[0],route)
            for i in range(len(route)-1):
                for k in range(i+2,len(route)+1):
                    candidate=route[:i]+route[i:k][::-1]+route[k:]
                    rr=self.times(v,jobs,candidate)
                    if rr is not None and (rr[1],rr[0])<best[:2]:best=(rr[1],rr[0],candidate)
            if best[2]==route:break
            route=best[2]
        return route,self.times(v,jobs,route)

    def ride(self,o,d,j,ready=None):
        parked_representatives(self.d,self.fleet)
        chosen=None;by_vehicle={}
        requested=self.t if ready is None else ready
        for vid,v in self.fleet.items():
            if self.road(v['x'],self.xy[o])>self.radius:continue
            jobs={**v['jobs'],j:{'o':o,'d':d,'requested':requested,'ready':requested}}
            old=self.times(v,v['jobs'],v['route']);assert old is not None
            if v['relocating'] is not None:
                prev=self.road(v['x'],v['relocating'])
                old=(self.gamma*prev+(1-self.gamma)*self.beta*prev**2,prev,{},{})
            new=self.route(v,jobs)
            if new is None:continue
            seq,(value,T,picks,drops)=new;diff=value-old[0]
            key=(self.sign*diff,drops[j],vid)
            candidate=dict(rank=key,veh=vid,o=o,d=d,route=seq,delta=diff,cost=value,prior_cost=old[0],
                           eta=drops[j]-self.t,wait=picks[j]-self.t,ready=requested)
            by_vehicle[vid]=candidate
            if chosen is None or key<chosen['rank']:chosen=candidate
        if chosen:return {**chosen,'by_vehicle':by_vehicle}
        return chosen

    def vehicles(self):
        return {vid:{'x':v['x'],'aboard':sorted(v['aboard']),'route':list(v['route']),'relocating':v['relocating'],
            'jobs':{j:{k:job[k] for k in ('o','d','requested','ready')} for j,job in v['jobs'].items()}} for vid,v in self.fleet.items()}

    def dispatch(self,evt,return_leg=False):
        j=evt['id'];o,d=evt['origin'],evt['destination'];root=evt['root'];cache={}
        def get(a,b,ready=None):
            key=(a,b,ready)
            if key not in cache:cache[key]=self.ride(a,b,j,ready)
            return cache[key]
        direct=get(o,d);choices=[]
        if direct:choices.append(dict(mode='r',score=self.sign*direct['delta'],elapsed=direct['eta'],a=None,b=None,pre=direct,post=None))
        if not return_leg:
            stations=self.d['graph']['stations'];k=self.d['dispatch']['station_k']
            entries=sorted(stations,key=lambda s:(self.trip(o,s),s))[:k]
            exits=sorted(stations,key=lambda s:(self.trip(s,d),s))[:k]
            for a,b in itertools.product(entries,exits):
                if (a,b) not in self.trains:continue
                pre,post=get(o,a),get(b,d)
                for mode in ('rtw','wtr','rtr'):
                    p=pre if mode!='wtr' else None;q=post if mode!='rtw' else None
                    if mode!='wtr' and not p or mode!='rtw' and not q:continue
                    wi=self.walk*self.trip(o,a) if not p else 0
                    wo=self.walk*self.trip(b,d) if not q else 0
                    enter=self.t+(p['eta'] if p else wi)
                    departure,arrive,base=self.train(a,b,enter)
                    if mode=='wtr':
                        q=get(b,d,arrive)
                        if not q:continue
                    elapsed=q['eta'] if mode=='wtr' else arrive+(q['eta'] if q else wo)-self.t
                    score=base+wi+wo+self.sign*((p['delta'] if p else 0)+(q['delta'] if q else 0))
                    choices.append(dict(mode=mode,score=score,elapsed=elapsed,a=a,b=b,pre=p,post=q))
        if not choices:
            self.halt={'event':j,'time':self.t,'reason':'No vehicle inside specified practical search radius for any available service mode.'};return
        # The station pair with the shortest projected duration is found for
        # each transit mode. Compare those options by the selected P1 delta.
        menu=[]
        for mode in ('r','rtw','wtr','rtr'):
            group=[v for v in choices if v['mode']==mode]
            if group:menu.append(min(group,key=lambda v:(v['elapsed'],v['score'],v['a'] or '',v['b'] or '')))
        c=min(menu,key=lambda v:(v['score'],v['elapsed'],v['mode']));p=c['pre'] or c['post']
        self.log.append(dict(time=self.t,request=j,root=root,origin=o,destination=d,mode=c['mode'],entry=c['a'],exit=c['b'],assigned=p['veh'],score=c['score'],
            before={'vehicles':self.vehicles()},actual_inserted_route=list(p['route']),selected_ride_origin=p['o'],selected_ride_destination=p['d'],
            alternatives=[{k:x[k] for k in ('mode','score','elapsed','a','b','pre','post')} for x in choices],
            viable_options=len(choices),menu=[dict(mode=x['mode'],score=x['score'],elapsed=x['elapsed'],a=x['a'],b=x['b']) for x in menu]))
        self.od[j]=(o,d)
        self.bybin[math.floor(self.t/self.delta)][self.nodes[o]['zone']]['at'].append(self.xy[o])
        ctx=dict(mode=c['mode'],a=c['a'],b=c['b'],root=root,final=d)
        v=self.fleet[p['veh']]
        if v['relocating'] is not None:self.moves.append(dict(t=self.t,switched=v['id'],x=v['x']));v['relocating']=None
        v['jobs'][j]={'o':p['o'],'d':p['d'],'requested':p['ready'],'ready':p['ready'],'context':ctx};v['route']=list(p['route'])
        self.alloc[j]=v['id']
        if c['mode']=='wtr':
            readiness=self.t+self.walk*self.trip(o,c['a']);self.enter_train(ctx,readiness)

    def enter_train(self,ctx,readiness):
        depart,arrival,_=self.train(ctx['a'],ctx['b'],readiness);root=ctx['root']
        self.rail.append(dict(root=root,mode=ctx['mode'],entry=ctx['a'],exit=ctx['b'],readiness=readiness,depart=depart,arrival=arrival,final=ctx['final']))
        if ctx['mode']=='rtw':
            self.push(arrival+self.walk*self.trip(ctx['b'],ctx['final']),'walk_finish',{'root':root})
        elif ctx['mode']=='rtr':
            data=dict(id=root+'/exit',origin=ctx['b'],destination=ctx['final'],root=root)
            self.push(arrival,'exit',data);self.project[root]=(arrival,self.nodes[ctx['b']]['zone'])

    def stop_time(self,v):
        if v['route']:
            j,act=v['route'][0];job=v['jobs'][j];y=self.xy[job['o'] if act=='p' else job['d']]
        elif v['relocating'] is not None:y=v['relocating']
        else:return self.nowhere,None
        arrive=self.t+self.road(v['x'],y)
        if v['route'] and act=='p':arrive=max(arrive,job['ready'])
        return arrive,y

    def advance(self,t):
        before=self.t
        for v in self.fleet.values():
            end,y=self.stop_time(v)
            if y is None:continue
            if self.road(v['x'],y)<=t-before:v['x']=y
            else:v['x']+=(t-before)/self.dir[int(y<v['x'])]*(1 if y>=v['x'] else -1)
        self.t=t
        for v in self.fleet.values():
            while True:
                end,y=self.stop_time(v)
                if end!=t:break
                if not v['route']:
                    self.moves.append(dict(t=t,arrived=v['id'],x=v['x']));v['relocating']=None;break
                j,action=v['route'].pop(0);job=v['jobs'][j]
                self.operations.append(dict(t=t,vehicle=v['id'],job=j,action=action,x=v['x'],origin=job['o'],destination=job['d'],requested=job['requested']))
                if action=='p':
                    assert len(v['aboard'])<self.cap and j not in v['aboard'];v['aboard'].add(j);job['picked']=t
                else:
                    assert j in v['aboard'];v['aboard'].remove(j);v['jobs'].pop(j)
                    duration=t-job['picked'];zone=self.nodes[job['o']]['zone']
                    self.bybin[math.floor(t/self.delta)][zone]['served'].append(duration)
                    ctx=job['context']
                    if ctx['mode'] in ('r','wtr'):self.finished[ctx['root']]=t
                    else:self.enter_train(ctx,t)

    def relocate(self):
        period=math.floor(self.t/self.delta);lag=list(range(period-3,period))
        stats=[self.bybin[b] for b in lag];rates=[];service=[];centers=[]
        projected=dict(self.project)
        for v in self.fleet.values():
            if not v['jobs']:continue
            _,_,_,eta=self.times(v,v['jobs'],v['route'])
            for j,job in v['jobs'].items():
                ctx=job['context']
                if ctx['mode']=='rtr':
                    _,after,_=self.train(ctx['a'],ctx['b'],eta[j]);projected[ctx['root']]=(after,self.nodes[ctx['b']]['zone'])
        for z in (0,1):
            windows=[q[z] for q in stats]
            if any(not w['at'] or not w['served'] or not sum(w['served']) for w in windows):
                self.halt=dict(time=self.t,epoch=self.h,reason='Original three-bin estimator has a zero denominator',
                    periods=lag,counts=[[(len(r['at']),len(r['served']),sum(r['served'])) for r in q] for q in stats]);return
            rates.append(sum(F(len(w['at']),self.delta) for w in windows)/3)
            rates[-1]+=sum(1 for t,zone in projected.values() if zone==z and self.t<=t<(period+1)*self.delta)/self.delta
            service.append(sum(F(len(w['served']),sum(w['served'])) for w in windows)/3)
            centers.append(sum(sum(w['at'])/len(w['at']) for w in windows)/3)
        idle=[[v['id'] for v in self.fleet.values() if not v['route'] and v['relocating'] is None and self.zone(v['x'])==z] for z in (0,1)]
        rel=self.d['relocation'];zr=list(map(F,rel['zone_time_per_unit_right_left']))
        times=[[abs(a-b)*zr[int(b<a)] for b in centers] for a in centers]
        counts=[len(ids)+extra for ids,extra in zip(idle,reserved_units(self.d))]
        if 'parked_fleet' in self.d:
            result=fleet_optimum(counts,rel['limits'],times,rel['flow_cost'],rel['theta'],rates,service,self.d['queue']['eta'],self.d['queue']['b'],self.wmin)
        else:
            result=best_relocation(rates,service,list(map(len,idle)),rel['limits'],times,rel['flow_cost'],rel['theta'],self.d['queue']['eta'],self.d['queue']['b'],self.wmin)
        self.queue.append(dict(time=self.t,epoch=self.h,rates=rates,service=service,centroids=centers,idle=counts,
            recent_three=stats,anticipated_exits=projected,zone_times=times,result=result));self.h+=1
        if result['status']!='proven_optimal':
            self.halt=dict(time=self.t,reason='P2 is infeasible at this epoch under the chosen printed W domain',epoch=self.h-1);return
        for z,vids in enumerate(idle):
            cross=result['optimum']['W'][z][1-z]
            if cross>len(vids):raise ValueError('Missing explicit moving vehicle')
            for vid in sorted(vids)[:cross]:
                self.moves.append(dict(t=self.t,departing=vid,origin=self.fleet[vid]['x'],target=centers[1-z]))
                self.fleet[vid]['relocating']=centers[1-z]

    def run(self):
        while not self.halt:
            request=self.heap[0][0] if self.heap else self.nowhere
            physical=min(self.stop_time(v)[0] for v in self.fleet.values())
            if min(request,physical)==self.nowhere:break
            self.advance(min(request,physical))
            if self.heap and self.heap[0][0]==self.t:
                _,_,kind,data=heapq.heappop(self.heap)
                if kind=='walk_finish':
                    self.finished[data['root']]=self.t;continue
                if kind=='exit':self.project.pop(data['root'],None)
                self.dispatch(data,return_leg=kind=='exit')
                if not self.halt and self.t>max(self.h*self.delta,F(self.d['policy']['warmup'])):self.relocate()
        return dict(sign=self.sign,W_min=self.wmin,dispatches=self.log,relocations=self.queue,relocation_movements=self.moves,riding_events=self.operations,train_segments=self.rail,
            finished=self.finished,served_original=len(self.finished),scheduled_original=len(self.d['demand']['events']),halt=self.halt,
            maximum_completion_time=max(self.finished.values(),default=None),final_event_time=self.t)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
    p.add_argument('--sign',type=int,choices=(-1,1),default=1);p.add_argument('--min-w',type=int,choices=(0,1),default=0)
    a=p.parse_args();world=World(json.loads(a.instance.read_bytes()),a.sign,a.min_w);res=world.run()
    a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(res,indent=2,default=str)+'\n','utf8')

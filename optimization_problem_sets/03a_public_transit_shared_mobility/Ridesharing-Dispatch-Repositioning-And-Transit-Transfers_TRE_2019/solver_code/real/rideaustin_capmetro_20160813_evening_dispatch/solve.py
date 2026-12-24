"""Execute the complete admission stream on the historical OSM graph and dated GTFS timetable."""
import gzip,heapq,hashlib,json,math
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from events import World
from build_dated_routing import meters
BASE=Path(__file__).resolve().parent

class DatedWorld(World):
    def __init__(self,sign,floor):
        data=json.loads((BASE/'dated-operating-input.json').read_text())
        m=json.loads((BASE/'dated-routing.json').read_text())
        par=json.loads((BASE/'parameters.json').read_text())
        self.speed=F(par['car_mm_per_second'])
        self.ped=m['modes']['walk']['millimeters'];self.walk_speed=F(par['walk_mm_per_second'])
        self.locations=m['coordinates']; self.snaps=m['modes']['drive']['snap_ids'];self.station=data['station_ids']
        self.schedule=defaultdict(list)
        for train in data['train_schedule']:self.schedule[train['origin'],train['dest']].append((train['dep'],train['arr']))
        for trips in self.schedule.values():trips.sort()
        self.g=defaultdict(dict); self.incoming=defaultdict(list)
        for line in gzip.decompress((BASE/'drive-edges.csv.gz').read_bytes()).splitlines():
            a,b,w=map(int,line.split(b','));self.g[a][b]=w;self.incoming[b].append((a,w))
        osm=json.loads(gzip.decompress((BASE/'osm-20160813-roads.json.gz').read_bytes()))
        self.road_xy={n['id']:[n['lat'],n['lon']] for n in osm['elements'] if n['type']=='node' and n['id'] in self.g}
        nodes={k:{'xy':[v], 'zone':min(range(2),key=lambda z:(meters(self.locations[k],self.locations[self.station[z]]),z))} for k,v in self.snaps.items()}
        d={'graph':{'nodes':nodes,'road_time_per_unit_right_left':[1,1],'walk_time_multiplier':1,'home':self.station,'stations':self.station},'transit':[{'entry':a,'exit':b} for a,b in self.schedule],
           'fleet':[{'id':f'fleet-{z}-{i:02}','location':name} for z,name in enumerate(self.station) for i in range(par['initial_taxis_per_station'])],
           'dispatch':{'gamma':par['gamma'],'beta':par['beta_per_second'],'station_k':2,'nearby_road_time':par['road_search_seconds']},'passenger_capacity':par['passenger_capacity'],'policy':{'delta':par['relocation_interval_seconds'],'warmup':0},
           'queue':{'eta':par['eta'],'b':par['b']},'relocation':{'limits':[par['parking_capacity_per_zone']]*2,'theta':par['theta']},'history':[],
           'demand':{'events':[{'id':q['ref'],'origin':q['origin'],'destination':q['dest'],'arrival':q['requested']} for q in data['requests']]}}
        super().__init__(d,sign,floor)
        self.xy=self.snaps
        for j,v in enumerate(data['history'],-3):
            for a in v['arrivals']:self.bybin[j][self.station.index(a['zone'])]['at'].append(a['point'])
            for a in v['completed']:self.bybin[j][self.station.index(a['origin_zone'])]['served'].append(a['duration'])

    @lru_cache(maxsize=None)
    def distances_to(self,target):
        dist={target:0}; q=[(0,target)]
        while q:
            d,u=heapq.heappop(q)
            if d!=dist[u]:continue
            for v,length in self.incoming[u]:
                n=d+length
                if n<dist.get(v,10**20):dist[v]=n;heapq.heappush(q,(n,v))
        return dist

    def walk_trip(self,a,b):return F(self.ped[a][b])/self.walk_speed
    def road(self,start,end):
        pre=0
        if isinstance(start,tuple):
            _,start,pre=start
        return (pre+self.distances_to(end)[start])/self.speed
    def progress(self,start,end,dt):
        distance=dt*self.speed
        if not distance:return start
        if isinstance(start,tuple):
            u,v,rest=start
            if distance<rest:return u,v,rest-distance
            start=v;distance-=rest
        ds=self.distances_to(end);u=start
        while distance and u!=end:
            v=min(v for v,w in self.g[u].items() if w+ds[v]==ds[u]);w=self.g[u][v]
            if distance<w:return (u,v,w-distance)
            u=v;distance-=w
        return u

    def zone(self,node):
        assert not isinstance(node,tuple)
        return min(range(2),key=lambda i:(meters(self.road_xy[node],self.locations[self.station[i]]),i))

    def centroid(self,windows):
        center=[sum(sum(self.locations[key][i] for key in w['at'])/len(w['at']) for w in windows)/3 for i in (0,1)]
        return min(self.road_xy,key=lambda n:(meters(self.road_xy[n],center),n))

    def train(self,a,b,ready):
        ts=self.schedule[a,b]
        for i,(dep,arr) in enumerate(ts):
            if dep<ready:continue
            headway=dep-ts[i-1][0] if i else ts[1][0]-dep
            return F(dep),F(arr),F(headway,2)+arr-dep
        return None

def run():
    d={}
    for sign in (1,-1):
        for floor in (0,1):
            w=DatedWorld(sign,floor)
            result=w.run()
            d[f'sign{sign}_flow{floor}']=result
            print(sign,floor,'served',result['served_original'],'halt',result['halt'],'operations',len(w.operations),'reloc',len(w.queue),'modes',[e['mode'] for e in w.log],flush=True)
    (BASE/'solution.json.gz').write_bytes(gzip.compress((json.dumps(d,default=str,sort_keys=True)+'\n').encode(),mtime=0))

if __name__=='__main__':run()

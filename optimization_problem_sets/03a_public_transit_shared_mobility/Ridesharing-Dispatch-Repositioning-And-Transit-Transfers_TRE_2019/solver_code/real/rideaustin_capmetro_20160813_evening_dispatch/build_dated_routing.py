"""Build subnetwork and all anchor routes from the dated Overpass capture. Python stdlib."""
import collections, gzip, hashlib, heapq, json, math
from pathlib import Path
from statistics import mean

BASE = Path(__file__).resolve().parent
def sha(data):
    return hashlib.sha256(data).hexdigest()

def meters(a, b):
    y1,x1=map(math.radians,a)
    y2,x2=map(math.radians,b)
    z=math.sin((y2-y1)/2)**2+math.cos(y1)*math.cos(y2)*math.sin((x2-x1)/2)**2
    return 12742017.6*math.asin(min(1, math.sqrt(z)))

def dijkstra(graph, start):
    dist={start:0}
    q=[(0,start)]
    while q:
        d,u=heapq.heappop(q)
        if d!=dist[u]: continue
        for v,c in graph[u].items():
            if d+c<dist.get(v,10**20):
                dist[v]=d+c
                heapq.heappush(q,(d+c,v))
    return dist

def permitted(t, mode):
    forbidden={'no','private','customers','delivery','agricultural','forestry','destination'}
    if mode=='drive':
        access=next((t[k] for k in ('motorcar','motor_vehicle','vehicle','access') if k in t),'yes')
        return access not in forbidden and t.get('highway') in {'motorway','motorway_link','trunk','trunk_link','primary','primary_link','secondary','secondary_link','tertiary','tertiary_link','unclassified','residential','living_street','service','road'} and t.get('service')!='driveway'
    access=t.get('foot',t.get('access','yes'))
    return access not in forbidden and t.get('highway') in {'primary','secondary','tertiary','unclassified','residential','living_street','service','road','footway','pedestrian','steps','path','track','cycleway'} and (t.get('highway')!='cycleway' or t.get('foot') in ('yes','designated','permissive'))

def make():
    raw=gzip.decompress((BASE/'osm-20160813-roads.json.gz').read_bytes())
    assert sha(raw)=='006b0c92696a08e762a0b3bcdb20027187ad7ba64ea1c067163d843d8443d7bf'
    source=json.loads(raw)['elements']
    data=json.loads((BASE/'dated-operating-input.json').read_bytes())
    points={n:[*xy] for n,xy in data['request_points'].items()}
    for k,v in data['stations'].items(): points[k]=v[1:]
    for z in data['station_ids']:
        centers=[]
        for window in data['history']:
            pts=[points[a['point']] for a in window['arrivals'] if a['zone']==z]
            centers.append([mean(v[j] for v in pts) for j in (0,1)])
        points['center-'+z]=[mean(v[j] for v in centers) for j in (0,1)]
    xy={n['id']:(n['lat'],n['lon']) for n in source if n['type']=='node'}
    node_tags={n['id']:n.get('tags',{}) for n in source if n['type']=='node'}
    ways=[n for n in source if n['type']=='way']
    report={'units':'integer millimetres; spherical great-circle segment lengths rounded to nearest millimetre','road_source_sha256':sha(raw),'input_sha256':sha((BASE/'dated-operating-input.json').read_bytes()),'coordinates':points,'modes':{}}
    for mode in ('drive','walk'):
        g=collections.defaultdict(dict);rev=collections.defaultdict(dict)
        barrier={'block','bollard','cycle_barrier','gate','lift_gate','swing_gate','bus_trap','jersey_barrier','sump_buster'} if mode=='drive' else {'wall','fence','gate','turnstile'}
        def blocked(u):
            t=node_tags[u]
            return t.get('barrier') in barrier and t.get('motor_vehicle' if mode=='drive' else 'foot',t.get('access','')) not in ('yes','permissive','designated')
        for way in ways:
            t=way['tags']
            if not permitted(t,mode):continue
            dirs=t.get('oneway:motorcar',t.get('oneway','yes' if t.get('junction')=='roundabout' or t['highway']=='motorway' else 'no')) if mode=='drive' else t.get('oneway:foot','no')
            for a,b in zip(way['nodes'],way['nodes'][1:]):
                if a==b or blocked(a) or blocked(b):continue
                w=max(1,round(1000*meters(xy[a],xy[b])))
                for u,v,allow in [(a,b,dirs!='-1'),(b,a,dirs not in ('yes','true','1'))]:
                    if allow: g[u][v]=min(w,g[u].get(v,w));rev[v][u]=g[u][v]
        ref=min(set(g)&set(rev),key=lambda u:(meters(xy[u],points['5534']),u))
        component=set(dijkstra(g,ref))&set(dijkstra(rev,ref))
        assert len(component)>1000
        snaps={k:min(component,key=lambda u:(meters(pos,xy[u]),u)) for k,pos in points.items()}
        if mode=='walk':
            snaps=report['modes']['drive']['snap_ids']
            assert set(snaps.values())<=component
            report['common_anchor_rule']='Use the nearest driving-component vertex for both modes after verifying that every such vertex belongs to the walking component.'
        mm_by_anchor={k:{j:ds[m] for j,m in snaps.items()} for k,n in snaps.items() for ds in [dijkstra(g,n)]}
        edges=sorted((u,v,w) for u in component for v,w in g[u].items() if v in component)
        out=''.join(f'{u},{v},{w}\n' for u,v,w in edges).encode()
        (BASE/(mode+'-edges.csv.gz')).write_bytes(gzip.compress(out,mtime=0))
        report['modes'][mode]={'node_count':len(component),'edge_count':len(edges),'edges_raw_sha256':sha(out),'snap_ids':snaps,'snap_meters':{k:round(meters(points[k],xy[n]),2) for k,n in snaps.items()},'millimeters':mm_by_anchor}
    (BASE/'dated-routing.json').write_text(json.dumps(report,indent=1,sort_keys=True)+'\n')
if __name__=='__main__':make()

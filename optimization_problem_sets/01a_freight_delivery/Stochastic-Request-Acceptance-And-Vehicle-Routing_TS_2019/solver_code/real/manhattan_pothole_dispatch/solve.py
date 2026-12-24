"""Solve all possible pre-bulletin anchors and compile the best Markov policy."""
import hashlib, itertools, json, subprocess, tempfile
from pathlib import Path
d=Path(__file__).resolve().parent
inst=json.loads((d/'instance.json').read_text())
coords=inst['coordinates_e5'];early=inst['early'];anchors=[0,*early]
def arc(a,b):
    if a==b:return 0
    x,y=coords[a];z,w=coords[b]
    return (111*abs(x-z)+84*abs(y-w)+19999)//20000+8*int(a!=0)
def duration(seq):return sum(arc(x,y) for x,y in zip(seq,seq[1:]))
pre={}
for a in anchors:
    opts=([0,*p,a] for p in itertools.permutations([i for i in early if i!=a]))
    pre[a]=min(opts,key=lambda seq:(duration(seq),seq))
    assert duration(pre[a])<=inst['release_minute']
cases=inst['scenarios']
horizon=inst['shift_minutes']-inst['release_minute']
jobs=[(a,c) for a in anchors for c in cases]
def chunks():
    yield str(len(jobs))
    for a,c in jobs:
        nodes=[*c['late'],a,0]
        yield f"{len(nodes)-2} {horizon}"
        for i in nodes:yield ' '.join(str(arc(i,j)) for j in nodes)
with tempfile.TemporaryDirectory(dir=d.parent) as temp:
    exe=Path(temp)/'route'
    subprocess.run(['g++','-std=c++17','-O2','-o',str(exe),str(d/'route.cpp')],check=True)
    proc=subprocess.run([str(exe)],input='\n'.join(chunks())+'\n',text=True,capture_output=True,check=True)
scans={a:[] for a in anchors};labels=0
for (a,c),line in zip(jobs,proc.stdout.splitlines(),strict=True):
    n,m,visited,*order=map(int,line.split())
    route=[c['late'][i] for i in order]
    assert n==len(route) and duration([a,*route,0])==m<=horizon
    scans[a].append(route);labels+=visited
totals={a:sum(map(len,routes)) for a,routes in scans.items()}
anchor=max(anchors,key=lambda a:(totals[a],-a))
# Key post-bulletin directions by (location, remaining set), without the day.
# Tied shortest completions can have several next stops; choose the smallest
# next location certified by such a suffix. The independent replay checks all.
next_stop={};assign={}
for case,route in zip(cases,scans[anchor]):
    batch=tuple(case['late']);selected=tuple(sorted(route))
    if batch in assign:assert assign[batch]==selected
    assign[batch]=selected
    loc=anchor
    for j,nxt in enumerate(route):
        key=(loc,tuple(sorted(route[j:])))
        next_stop[key]=min(nxt,next_stop.get(key,nxt));loc=nxt
bundle=dict(anchor=anchor,early_route=pre[anchor],early_arrival_minute=duration(pre[anchor]),
    anchor_totals=totals,scenario_maxima_by_anchor={a:list(map(len,rs)) for a,rs in scans.items()},
    assignments=[[list(k),list(v)] for k,v in sorted(assign.items())],
    next_moves=[[loc,list(k),v] for (loc,k),v in sorted(next_stop.items())],
    accepted_site_days=totals[anchor],calendar_days=len(cases),forward_labels=labels)
(d/'solution.json').write_text(json.dumps(bundle,separators=(',',':'))+'\n')

"""Search physical short-turn and recovery schedules for the 2 October 2023 operating envelope."""
from pathlib import Path
import collections,heapq,itertools,json,math,time
root=Path(__file__).resolve().parent; s=root/'sources'
read=lambda n:json.loads((s/n).read_bytes())
ref=read('reference-traces.json'); inputs=read('paper-operating-inputs.json')
T=45360; E=52920
# Absolute seconds on service day. Round the public bulletin interval outward to minutes.
terminal=(0,15);control=(4,7);count=(4,9);Turn=180;Dwell=25;reverse=205;terminal_turn=(180,180)
def path(a,b):return list(range(a,b+(1 if b>=a else -1),1 if b>=a else -1))
def sep(u,v):return u if u<v else 15-u
def clock(seq,start):
    ts=[start]
    for u,v in zip(seq,seq[1:]):ts.append(ts[-1]+(reverse if u==v else arcs[int(v>u)][sep(u,v)]))
    return ts
target=[next(j for j in ref[rr] if j['times'][15-control[rr] if rr==0 else control[rr]]==E+dx) for rr,dx in [(0,540),(1,1140)]]
arcs=[tuple(b-a for a,b in zip(j['times'],j['times'][1:])) for j in target]
patterns=[[j['times'][15-control[rr] if rr==0 else control[rr]] for j in ref[rr] if j['times'][0]>E-2200 and j['times'][0]<E+7200 and (j['times'][15-control[rr] if rr==0 else control[rr]]-T)%50==0 and tuple(b-a for a,b in zip(j['times'],j['times'][1:]))==arcs[rr]] for rr in range(2)]
outpath=[path(terminal[rr],control[rr]) for rr in range(2)];inpath=[list(reversed(pp)) for pp in outpath]
full=[path(15,0),path(0,15)]
pref=[clock(pp,0)[-1]+reverse for pp in outpath];ret=[clock(pp,0)[-1] for pp in inpath]
fpref=[clock(fp,0)[fp.index(ctrl)] for fp,ctrl in zip(full,control)]
def partial_state(rr,phase,h):
    n=count[rr];term=terminal[rr];ctrl=control[rr]
    # Construct periodic prehistory on the observed open operating circuit; there is
    # no depot injection. Vehicles may stand at the open outer terminus during slack.
    assert n*h>=pref[rr]+ret[rr]+terminal_turn[rr]
    stock=[];bars=[];partial=[]
    for v in range(n):
        eta=T+phase+v*h;previous=eta-n*h
        ready=previous+ret[rr]+terminal_turn[rr]
        if eta-pref[rr]<T:
            bars.append(eta-reverse);partial.append(v)
        stock.append({'vehicle':f'{rr}-{v}','side':rr,'earliest_terminal_ready':ready,'return_eta':eta,'preceding_eta':previous,'initial_return':v in partial,'initial_phase':'inbound to short turn' if v in partial else ('outward previous return approaching outer terminus' if previous+ret[rr]>T else 'turning/ready at outer terminus')})
    return stock,bars
def job(rr,k,eta,stage=None):
    if stage=='partial':pp=inpath[rr];t=eta
    elif stage=='loop':pp=outpath[rr]+inpath[rr];t=eta-pref[rr]
    else:stage='regular';pp=full[rr];t=eta-fpref[rr]
    return {'agent':rr,'phase':stage,'path':pp,'times':clock(pp,t),'eta':eta,'slot':k}
def events(jj):
    for j in jj:
        rr=j['agent']; ix=len(outpath[rr]) if j['phase']=='loop' else 0
        for k,(s,t) in enumerate(zip(j['path'],j['times'])):yield (1-rr if k<ix else rr),s,t
def good_headways(jj):
    last={}
    for a,b,t in sorted(events(jj)):
        if t-last.get((a,b),-1e6)<100:return False
        last[a,b]=t
    return True
def makeside(rr,phase,h,last_loop_offset):
    f,b=partial_state(rr,phase,h)
    if not b:return
    jj=[];eta=T+phase;k=0
    while eta<E+reverse:
        if eta>=E+last_loop_offset:break
        st='partial' if k<len(b) else 'loop'
        jj.append(job(rr,k,eta,st));k+=1;eta+=h
    if not jj or jj[-1]['eta']<E-250:return
    return jj,f,b
def regular_suffix(rr,last,finish,h,minfirst):
    # Enumerate sparse finite service schedules with control headways in H; the
    # last departure is pinned to an authentic full WTT trace in this direction.
    H=tuple(range(100,501,50))
    def rec(prev,seq):
        rem=finish-prev
        if rem<=0:return
        for gap in sorted(H,key=lambda x:(abs(x-h),x)):
            eta=prev+gap
            if not seq and eta<minfirst:continue
            if eta==finish:
                yield seq+[eta]
            elif eta<finish and finish-eta>=100 and len(seq)<9 and gap>=h-50:
                yield from rec(eta,seq+[eta])
    for a in itertools.islice(rec(last,[]),8):yield [job(rr,k,e) for k,e in enumerate(a)]
def assign(jj,stocks):
    pools=[[],[]]
    for rr,f in enumerate(stocks):
        for v in f:
            if not v['initial_return']:heapq.heappush(pools[rr],(v['earliest_terminal_ready'],v['vehicle']))
    tagged=[]
    for j in sorted(jj,key=lambda x:(x['times'][0],x['phase'],x['agent'])):
        j=dict(j);rr=j['agent'];side=(1-rr) if j['phase']=='regular' else rr
        if j['phase']=='partial':vehicle=stocks[rr][j['slot']]['vehicle']
        else:
            if not pools[side] or pools[side][0][0]>j['times'][0]:return
            _,vehicle=heapq.heappop(pools[side])
        j['vehicle']=vehicle;heapq.heappush(pools[rr],(j['times'][-1]+terminal_turn[rr],vehicle));tagged.append(j)
    for i,j in enumerate(tagged,1):j['id']=i
    return tagged
def candidates():
    # Each loop whose empty-turn arrival precedes clearance remains on its own side.
    opts=[[],[]]
    for rr in range(2):
        checked=set()
        c0=clock(path(control[1-rr],control[rr]),0)[-1]
        for h in [350,400,450,500,300]:
            if count[rr]*h<pref[rr]+ret[rr]+terminal_turn[rr]:continue
            for ph in [250,300,350,400]:
                for cut in [205,150,100,50,0,-50,-100,-150,-200]:
                    m=makeside(rr,ph,h,cut)
                    if m is None:continue
                    jj,f,b=m;last=jj[-1]['eta']
                    if last+500<E+max(205,c0):continue
                    sig=(ph,h,last)
                    if sig in checked:continue
                    checked.add(sig)
                    if not (all(v<=T+ph+k*h-reverse for k,v in enumerate(b)) and T+ph-(T-100) in range(100,501,50)):continue
                    for finish in [t for t in patterns[rr] if t>E][:2]:
                        if finish<=E:continue
                        for hp in [400,450,350,500]:
                            for suffix in regular_suffix(rr,last,finish,hp,E+max(205,c0)):
                                jobs=jj+suffix
                                if not good_headways(jobs):continue
                                k=tuple(j['eta'] for j in jobs)
                                opts[rr].append((k,jobs,f,b,(ph,h)))
            # End nested phase/endpoint loops.
        seen=set();unique=[]
        for row in opts[rr]:
            if row[0] in seen:continue
            seen.add(row[0]);unique.append(row)
        opts[rr]=unique
    return opts

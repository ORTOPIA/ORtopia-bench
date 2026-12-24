"""Check carry-in motions, finite terminal tracks, and optional follow-on circulation."""
import heapq,itertools
import schedule as m
def prehistory(stocks):
    moves=[]
    for rr,vs in enumerate(stocks):
        for v in vs:
            if v['preceding_eta']>=m.T:return None
            for pp,t in [(m.inpath[rr],v['preceding_eta'])]+([(m.outpath[rr],v['return_eta']-m.pref[rr])] if v['initial_return'] else []):
                times=m.clock(pp,t)
                direction=int(pp[-1]>pp[0]);moves.extend((direction,o,t) for o,t in zip(pp,times) if t>=m.T)
    return moves
def terminal_history(jobs,stocks):
    traces=[[],[]]
    for rr,vs in enumerate(stocks):
        for v in vs:
            traces[rr].append((v['preceding_eta']+m.ret[rr],1,v['vehicle']))
            if v['initial_return']:traces[rr].append((v['return_eta']-m.pref[rr],-1,v['vehicle']))
    for j in jobs:
        for rr,term in enumerate(m.terminal):
            if j['path'][0]==term:traces[rr].append((j['times'][0],-1,j['vehicle']))
            if j['path'][-1]==term:traces[rr].append((j['times'][-1],1,j['vehicle']))
    return traces
def occupancy(jobs,stocks,end):
    worst=[]
    for ev in terminal_history(jobs,stocks):
        occ=set();peak=0
        for t,delta,v in sorted(ev):
            if t>end:break
            if delta>0:
                if v in occ:return None
                occ.add(v)
            elif v not in occ:return None
            else:occ.remove(v)
            if t>=m.T:peak=max(peak,len(occ))
        worst.append(peak)
    return worst
def consecutive(events):
    last={}
    for r,o,t in sorted(events):
        if t-last.get((r,o),-999999)<100:return False
        last[r,o]=t
    return True
def continuation(jj,ss):
    pre=prehistory(ss)
    if pre is None:return
    ori=list(jj);es=list(m.events(jj))+pre
    if not consecutive(es):return
    last=[max(j['eta'] for j in jj if j['agent']==rr) for rr in [0,1]]
    end=max(j['times'][-1] for j in jj)
    # Demonstrate a through-running return path for trains reaching either outer
    # terminus until all evaluated paths finish. No depot stock is drawn.
    for _ in range(40):
        occ=occupancy(jj,ss,end)
        if occ and max(occ)<=2:return jj[len(ori):],occ
        if not occ:return
        candidates=[]
        for rr in range(2):
            origin_side=1-rr
            for h in range(100,501,50):
                a=m.job(rr,100+len(jj),last[rr]+h)
                origin=a['times'][0]
                if origin>end or origin<m.T or min(a['times'][a['path'].index(m.control[origin_side])],a['eta']-205)<m.E:continue
                if not consecutive(es+list(m.events([a]))):continue
                # Preserve the exact already-solved vehicle chains. Use a vehicle
                # during a free interval only if its future required start location
                # is compatible. Here every staged later use is at its old terminal,
                # so take units only after their final original marked assignment.
                avail=[]
                for side0,vs in enumerate(ss):
                    for v in vs:
                        z=v['vehicle'];used=[j for j in jj if j['vehicle']==z]
                        lastj=max(used,key=lambda j:j['times'][-1]) if used else None
                        if lastj:
                            if lastj['path'][-1]!=a['path'][0]:continue
                            ready=lastj['times'][-1]+180
                        else:
                            if side0!=origin_side or v['initial_return']:continue
                            ready=v['earliest_terminal_ready']
                        if ready<=origin:avail.append((ready,z))
                if not avail:continue
                ready,z=min(avail);a['vehicle']=z;a['id']=100000+len(jj)
                # Only the side with a predicted overflow receives relief priority.
                candidates.append((int(occ[origin_side]<=2),origin,rr,a))
                break
        if not candidates:return
        _,_,rr,add=min(candidates,key=lambda x:x[:3]);jj=jj+[add];es+=list(m.events([add]));last[rr]=add['eta']
    return

"""P0020 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    n=d['cars'];idx=np.arange(n);order,position,lane,release=(np.asarray(s[k]) for k in ('upstream','position','lane','release'))
    if any(x.shape!=(n,) or x.dtype.kind not in 'iu' for x in (order,position,lane,release)) or not np.array_equal(np.sort(order),idx) or not np.array_equal(np.sort(position),idx):return {'passed':False,'objective':0.}
    if np.any((lane<0)|(lane>=d['lanes'])) or np.any((release!=-1)&((release<idx)|(release>=n))):return {'passed':False,'objective':0.}
    lastpos={};lastrel={};depart={};occupancy=np.zeros(d['lanes'],dtype=int)
    color=a['color'][order];body=a['body'][order];c=d['paint_limit']
    if np.any(np.all(np.lib.stride_tricks.sliding_window_view(color,c+1)==color[:n-c,None],axis=1)):return {'passed':False,'objective':0.}
    for i,(out,line,time) in enumerate(zip(position,lane,release)):
        if out<=lastpos.get(line,-1) or (time>=0 and (time in depart or time<=lastrel.get(line,-1))):return {'passed':False,'objective':0.}
        lastpos[line]=out;lastrel[line]=n if time<0 else time
        if time>=0:depart[time]=i
    previous=0
    for i in idx:
        if (release[i]!=i and position[i]<=i) or (i>0 and release[i]==i and position[i]!=previous):return {'passed':False,'objective':0.}
        occupancy[lane[i]]+=1
        if i in depart:
            v=depart[i]
            if v!=i and position[i]<=position[v]:return {'passed':False,'objective':0.}
            occupancy[lane[v]]-=1;previous+=1
        if occupancy.max()>d['lane_capacity']:return {'passed':False,'objective':0.}
    req=a['requirements'][order[np.argsort(position)]];delta=np.abs(req.cumsum(axis=0)-(idx+1)[:,None]*req.mean(axis=0))
    exact=(np.diff(body)!=0,np.diff(color)!=0,delta)
    recorded=(s['body_change'],s['color_change'],s['option_deviation'])
    for bound,value in zip(exact,recorded):
        if value.shape!=bound.shape or not np.isfinite(value).all() or np.any(value<bound-1e-5):return {'passed':False,'objective':0.}
    parts=[float(v.sum()) for v in recorded]
    return dict(passed=True,objective=float(np.dot(d['weights'],parts)),components=parts,
                schedule_cost=float(np.dot(d['weights'],[v.sum() for v in exact])))

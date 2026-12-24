"""Recombine full trips, then restore chronology by a matching of every changed depot slot."""
from pool import *
from datetime import datetime,timezone
def get_slot_data(r):
    sol,_=encode(r);t=sol['time'];rows=[]
    for k,schedule in enumerate(r):
        start=0.
        for h,p in enumerate(schedule):
            a=p[-1];end=t[a]+S[a]+T[a,N]
            suffix=[i for z in schedule[h+1:] for i in z]
            rows.append((tuple(map(int,p)),k,h,start,end,t[suffix]-lo[suffix],t[suffix]-hi[suffix]))
            start=end
    return rows
def route_clock(p):
    d=0.;off=[];i=N
    for j in p:
        d+=T[i,j];off.append(d);d+=S[j];i=j
    return d+T[i,N],np.array(off)
def components(old,new):
    """Each connected component is itself a legal change of set partition."""
    left=old-new;right=new-old
    by_old={i:p for p in left for i in p}
    by_new={i:p for p in right for i in p}
    assert set(by_old)==set(by_new)
    unseen=set(by_old)
    while unseen:
        work=[min(unseen)];a=set();b=set()
        while work:
            i=work.pop()
            if i not in unseen:continue
            unseen.remove(i)
            for deck,seen in ((by_old,a),(by_new,b)):
                if deck[i] not in seen:
                    seen.add(deck[i]);work.extend(deck[i])
        assert sorted(i for p in a for i in p)==sorted(i for p in b for i in p)
        yield a,b
def choose_parts(r,selected,savings):
    old=set(flatten(r));val=encode(r)[1];changes=list(components(old,set(selected)))
    if len(changes)<2:return r
    changes.sort(key=lambda pair:sum(savings[p] for p in pair[1])-sum(savings[p] for p in pair[0]))
    for a,b in changes:
        if abs(len(a)-len(b))>2:continue
        proposal=(old-a)|b
        candidate=assign(r,proposal)
        cost=encode(candidate)[1]
        if cost<val-1.e-6:
            r=candidate;val=cost;old=proposal
    return r
def add_extra(routes,p):
    d,off=route_clock(p);best=1.e100
    for k,row in enumerate(routes):
        stamps=[0.];lo_diff=[];hi_diff=[];start=0.
        for t in row:
            dt,offset=route_clock(t);u=np.array(t)
            lo_diff.append(offset+start-lo[u]);hi_diff.append(offset+start-hi[u])
            start+=dt;stamps.append(start)
        extra=0.
        for h in range(len(stamps)-1,-1,-1):
            if h<len(row):
                e=lo_diff[h];l=hi_diff[h]
                extra+=3*(np.maximum(0.,np.maximum(-e-d,l+d))-np.maximum(0.,np.maximum(-e,l))).sum()
            t=off+stamps[h]
            total=extra+3*np.maximum(0.,np.maximum(lo[list(p)]-t,t-hi[list(p)])).sum()
            if total<best:best=total;where=(k,h)
    k,h=where
    routes[k].insert(h,list(p))
def assign(r,new,weight=0.,preferred=None):
    slots=get_slot_data(r);new=set(new)
    assert sorted(i for p in new for i in p)==list(range(N))
    occupied=set(s[0]for s in slots)
    freed=[u for u in slots if u[0] not in new]
    incoming=sorted(new-occupied)
    n=len(freed)
    if not n and not incoming:return r
    incoming.extend([()]*(n-len(incoming)))
    starts=np.array([u[3] for u in freed]);length=np.array([u[4]-u[3] for u in freed])
    c=np.empty((len(incoming),n))
    for i,p in enumerate(incoming):
        d,off=route_clock(p)
        clock=starts[:,None]+off[None,:]
        penalty=3*np.maximum(0,np.maximum(lo[list(p)]-clock,clock-hi[list(p)])).sum(axis=1)
        if preferred is not None and p:
            penalty+=weight*np.abs(starts-preferred[p])
        c[i]=penalty
        for j,u in enumerate(freed):
            if u[5].size==0:continue
            dt=d-length[j]
            c[i,j]+=3.*np.maximum(0.,np.maximum(-u[5]-dt,u[6]+dt)).sum()
    v=[[list(p)for p in row]for row in r]
    rows,cols=linear_sum_assignment(c)
    for i,j in zip(rows,cols):
        _,k,h,*_=freed[j];v[k][h]=list(incoming[i])
    v=[[p for p in row if p]for row in v]
    if not all(v):return r
    for i in sorted(set(range(len(incoming)))-set(rows)):add_extra(v,incoming[i])
    assert set(flatten(v))==new
    return v
def commit(r,source,d,step,proxy,method):
    sol,expected=encode(r); assert expected<d['upper_bound']-1.e-7
    stream=io.BytesIO();np.savez_compressed(stream,**sol);raw=stream.getvalue()
    folder=here/('round_%03d'%(len(list(here.glob('round_*')))+1));folder.mkdir()
    path=folder/'solution.json';(folder/'solution.npz').write_bytes(raw)
    path.write_text(json.dumps({'npz_base64':base64.b64encode(raw).decode('ascii')}),encoding='utf8')
    verdict=verify(path)
    assert verdict['objective']<d['upper_bound']-1.e-7 and verdict['max_violation']==0.
    (folder/'verified.json').write_text(json.dumps(verdict,indent=2),encoding='utf8')
    upper=verdict['objective'];lower=d['lower_bound']
    meta=dict(case_key='P0494-large',case='H001',problem_id='P0494',sense='min',instance_sha256=task['hashes'][0],array_sha256=task['hashes'][1],lower_bound=lower,lower_source=d['lower_certificate'],upper_bound=upper,prior_upper_bound=d['upper_bound'],improvement=d['upper_bound']-upper,width_pct=100*(upper-lower)/upper,target_met=100*lower>99*upper,optimality_proved=False,checker=str(checker),checker_sha256=sha(checker),strict_passed=True,solution_sha256=sha(path),raw_candidate_sha256=sha(folder/'solution.npz'),source_npz_sha256=sha(source),solution='solution.json',used_lockers=M,trips=len(flatten(r)),method=method,trial=step,approximate_master_gain_only=proxy,scope='Only full chronological replay accepted as a feasible upper bound.',max_violation=verdict['max_violation'])
    (folder/'result.json').write_text(json.dumps(meta,indent=2),encoding='utf8')
    return folder,upper
def run(seconds,seed):
    assert 0<seconds<3850
    from eject import descent
    t=time.monotonic();deadline=t+seconds
    d,r,source=current()
    best=d['upper_bound']
    lower=read(base.parents[1]/d['lower_certificate'])
    if 'knots' not in lower:lower=read(base/'lower'/'best.json')
    tab=tax(lower['knots'])
    near=np.argsort(T[:N,:N],axis=1)[:,1:]
    rng=np.random.default_rng(seed)
    historical=historic();counts=coverage()
    for it in range(40):
        if time.monotonic()>deadline-20:break
        old=set(flatten(r));count=len(old)
        num=int(rng.integers(60,count))
        focus=sorted(old)
        if it%3==0:
            score={p:start for p,k,h,start,*_ in get_slot_data(r)}
            focus.sort(key=lambda p:score[p]+rng.gumbel(0,28))
        else:rng.shuffle(focus)
        rare=complements(old,near,rng,counts,25+10*(it%4))
        arr=extend(historical.union(old).union(rare),focus[:num],near,rng,1+it%2,[10,18,26][it%3])
        pool,price,duration,start=compress(arr,tab,old)
        proxy0=sum(p for u,p in zip(pool,price)if u in old)
        u=price.copy()
        if it>0:u+=rng.normal(0.,[0.,8.,15.,28.][it%4],len(u))
        if it%3:u+=np.array([0. if p in old else 4. for p in pool])
        chosen=master(pool,u,count,min(9.,max(2.,deadline-time.monotonic()-16.)),[20,45,0][it%3],old,2 if it%3 else 0)
        if chosen is None:
            print('No integral solution before time limit',it,len(pool),flush=True);continue
        selected={pool[k]:start[k] for k in chosen}
        historical.update(selected)
        saved=proxy0-sum(price[chosen])
        val=1.e30
        if set(selected)!=old:
            parts=choose_parts(r,selected,dict(zip(pool,price)))
            for v in (None,0.,1.5,5.):
                if v is None:
                    if parts is r:continue
                    candidate=parts
                else:candidate=assign(r,selected,v,selected)
                candidate=descent(candidate,seed+it,5)
                cost=encode(candidate)[1]
                if cost<val:val=cost;winner=candidate
            if val<best-1.e-6:
                folder,best=commit(winner,source,dict(d,upper_bound=best),it,saved,'Full task set partition with historical trips and explicit elementary prefix candidates, followed by changed-slot matching and fleet scheduling.')
                source=folder/'solution.npz'
                r=winner
        print(it,'columns',len(pool),'changed',len(set(selected)-old),'proxy',round(saved,3),'replayed',val,'best',best,'elapsed',round(time.monotonic()-t,1),flush=True)
if __name__=='__main__':
    run(float(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 341860)


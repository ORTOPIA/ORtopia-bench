"""Fourth large search. No optimization model below is used for a global bound."""
from engine4 import *
from exchange4 import combine_moves

def integrate(cur,moves,pool,rosterdata,rng,stats,deadline):
    # Let the optimizer splice compatible pieces of otherwise overlapping
    # moves by exposing each route as a variable in its own right.
    if not moves or time.monotonic()>deadline:return []
    ids=np.unique(np.concatenate([item[0] for item in moves]))
    if len(ids)<4:return []
    old=cur[ids];k=len(ids)
    alt=np.vstack([item[1] for item in moves])
    tk=np.unique(keysets(alt),return_index=True)[1]
    alt=alt[tk[~np.isin(keysets(alt[tk]),keysets(old))]]
    if not len(alt):return []
    rows=np.vstack((old,alt))
    coverage=incidence(rows,old[old>=0]).T.tocsr()
    c,dual,fee,tax,data=metrics(rows,pool.P,pool.sets)
    pairs=windows(rosterdata,rng,10)
    W,top=restrict_windows(data,k,pairs,int(rng.choice([6,7,8,10,11])))
    A=vstack([coverage,csr_matrix(W)],format='csr')
    ub=np.r_[np.ones(coverage.shape[0]),top]
    lb=np.r_[np.ones(coverage.shape[0]),np.zeros(len(top))]
    obj=c-dual+fee*float(rng.choice([0.,.2,.52,.86]))
    h=Master(obj,A,lb,ub,.25,int(rng.integers(1,10**6)))
    sel=h.branch(np.r_[np.ones(k),np.zeros(len(alt))])
    stats['splices']+=1
    if sel is None:return []
    return components(ids,old,rows[sel],c[:k],c[sel])

def neighborhoods(pool,cur,S,epoch,stats,rng,deadline):
    changes=[]
    budget=min(deadline,time.monotonic()+float(rng.choice([1.9,2.7,3.6])))
    for attempt in range(14):
        if time.monotonic()>budget:break
        stats['regions']+=1
        j=stats['regions']
        mode=int(rng.choice([0,1,2,3,4,5],p=[.31,.16,.18,.06,.17,.12]))
        size=int(rng.integers(16,26)) if attempt%3 else int(rng.integers(26,39))
        if j%9==0:size=int(rng.integers(40,58))
        ids=cluster(S,rng,size,mode)
        stats['largest_region']=max(stats['largest_region'],size)
        timeout=.38 if size<=21 else .57 if size<28 else .91 if size<40 else 1.6
        found=regional(pool,S,cur,ids,rng,stats,deadline,timeout,j)
        if found:
            stats['changes']+=len(found)
            stats['saving_changes']+=sum(int(it[-1]<-1.e-7) for it in found)
            stats['widest_change']=max(stats['widest_change'],max(len(it[0]) for it in found))
            changes.extend(found)
    return changes

def drive4(folder,source,seconds,seed0):
    folder.mkdir(exist_ok=False)
    for f in ('verify.py','optimize.py','block_mip.py','core.py','trade.py','sparse3.py','finish.py','large4.py','engine4.py','tail4.py','exchange4.py','audit4.py'):
        (folder/f).write_bytes((HERE/f).read_bytes())
    t0=time.monotonic();deadline=t0+seconds
    rng=np.random.default_rng(seed0)
    base,P,sets,support,mass,inputs=prepare_inputs(folder)
    cur,slots=read(source);startcost=score=best=float(attrs(cur)[1].sum())
    bestcur=cur.copy();bestslots=slots.copy()
    shortsets=sets[0],sets[1],np.maximum(0.,sets[2])
    extra=enrich(cur,rng,P,shortsets,min(deadline-9,time.monotonic()+seconds*.065),[])
    pool=RoutePool(np.vstack([base]+extra),P,sets,support,mass)
    gpool=pool.rows,pool.ptr
    config=dict(seed=seed0,seconds=seconds,source=str(source),source_sha256=digest(source),hashes=TASK['hashes'],pools=inputs,merged_routes=len(pool.rows),supplement=sum(len(r) for r in extra),lp_support=len(support),lp_weight=float(mass.sum()),scope='Restricted LP and integer models select heuristic neighborhoods. Only global checker validation establishes the new feasible upper bound.')
    (folder/'config.json').write_text(json.dumps(config,indent=2))
    print('initial',best,'ready',round(time.monotonic()-t0,2),flush=True)
    proximity=pool.local+.95*pool.graph
    epoch=idle=count=0;stats=Counter();trace=[];bank=[]
    while time.monotonic()<deadline:
        epoch+=1
        moved=[]
        S=roster(cur,pool);S['wall']=pressure(S['profile'])
        moved.extend(neighborhoods(pool,cur,S,epoch,stats,rng,deadline))
        summary=state(cur,P)
        for rep in range(145 if epoch%4 else 215):
            if time.monotonic()>deadline:break
            count+=1;stats['small_groups']+=1
            ids=choose(cur,rng,count,proximity,summary)
            if rep%5==1:
                ids=cluster(S,rng,int(rng.integers(3,8)),int(rng.choice([0,2,4])))
            coeff,_=params(P,rng)
            if rep%4==0:
                windows4=np.asarray([[74,445],[74,439],[68,445],[80,445],[87,445]],float)
                additions=np.c_[windows4,rng.uniform(.002,.022,len(windows4))]
                coeff=np.vstack((coeff,additions))
            theta=float(rng.choice([.21,.35,.47,.69,.94],p=[.14,.27,.32,.19,.08]))
            found=pricing(cur,ids,rng,gpool,coeff,theta)
            if found is not None:moved.append(found)
        moved.extend(bank_active(cur,bank))
        cache=set();moves=[]
        def offer(change):
            rem,add,delta=change
            tag=(tuple(sorted(rem)),round(delta,7))
            if tag not in cache:
                cache.add(tag);moves.append(change)
        for change in moved:offer(change)
        if len(moves)>115:
            prioritize=np.array([z for _,_,z in moves])+rng.normal(0,.12,len(moves))
            ix=np.argsort(prioritize)[:115]
            moves=[moves[i] for i in ix]
        for change in integrate(cur,moves,pool,S,rng,stats,deadline):offer(change)
        bank=[encode_move(cur,item) for item in moves][:89]
        stats['unique']+=len(moves)
        new=combine_moves(cur,moves,rng,stats,deadline)
        if new is not None:
            v=float(attrs(new[0])[1].sum())
            if v<score-1e-7:
                cur,slots=new;score=v;stats['trades']+=1
        elif idle>=1 and time.monotonic()+12<deadline:
            candidates=[c for c in moves if -.001<c[2]<.22 or (len(c[1])<len(c[0]) and c[2]<.43)]
            rng.shuffle(candidates)
            candidates.sort(key=lambda c:len(c[1])-len(c[0]))
            for item in candidates:
                shifted=apply(cur,[item])
                if shifted is not None:
                    cur,slots=shifted;score=float(attrs(cur)[1].sum())
                    stats['diversifications']+=1;break
        if epoch%3==1:
            summary=state(cur,P)
            for rep in range(125):
                if time.monotonic()>deadline:break
                count+=1;stats['direct_groups']+=1
                ids=choose(cur,rng,count,proximity,summary)
                theta=float(rng.choice([.27,.44,.62,.82]))
                t=group(cur,ids,rng,gpool,theta,25000)
                if t is not None:
                    cur,slots,score,*_=t;stats['direct']+=1
                    summary=state(cur,P)
        score=float(attrs(cur)[1].sum())
        if score<best-1e-7:
            best=score;bestcur=cur.copy();bestslots=slots.copy();idle=0
            f=folder/'proposal.json';f.write_text(json.dumps(packet(cur,slots)))
            assert abs(replay(f)['objective']-best)<1e-7
            stats['improvements']+=1
        else:
            idle+=1
            if score>best+.59 or idle%10==0:
                cur=bestcur.copy();slots=bestslots.copy();score=best
        elapsed=round(time.monotonic()-t0,2)
        trace.append([elapsed,count,len(moves),score,best,len(cur),stats['regions']])
        print('epoch',epoch,'time',elapsed,'small',count,'regions',stats['regions'],'mip',stats['mip_improved'],'moves',len(moves),'score',round(score,6),'best',round(best,7),'trips',len(cur),flush=True)
        (folder/'stats.json').write_text(json.dumps(dict(totals=stats,trace=trace)))

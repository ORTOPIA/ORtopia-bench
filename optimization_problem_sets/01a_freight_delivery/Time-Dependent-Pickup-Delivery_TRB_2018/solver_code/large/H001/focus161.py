"""Stage four: full library LP pricing, simultaneous donor repair, directional packet expansion.
The master sees a finite set of known routes. Its objective never serves as a global upper bound.
"""
from chain161 import *
from master161 import price_all,direct_mip,largest
from stars161 import request_bits,star
from paths4 import paths
from targets161 import guidance,targeted
from beam161 import packets,expand
def archive(init):
    lib=np.load(root/'library.npz')
    files=sorted(root.glob('exchange_*.npy'))
    for stage in ('stage3','stage3b'):files.extend(sorted((root/stage).glob('new_*.npy')))
    more=np.vstack([init]+[np.load(p) for p in files])
    return compress(np.vstack((lib['rows'],more)),np.r_[lib['values'],evaluate(more,D)])
def assign_order(trial,old):
    # Keep records in roughly comparable vehicle order for diagnostics.
    from scipy.optimize import linear_sum_assignment
    overlap=(incidence(old).T@incidence(trial)).toarray()
    i,j=linear_sum_assignment(-overlap)
    return trial[j]
def neighborhood(master,prof,req,values,rng,turn,hot):
    cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
    pi,fee,fraction,score=master
    sizes=[36,14,18,9,25,36,17]
    limits=[850,650,950,650,1150,1750,1050]
    q=turn%len(sizes);size=sizes[q]
    if size>=36:active=(1<<36)-1
    else:
        # Freeze outsiders. Start with a high weight LP route or a high-slack vehicle.
        pick=np.flatnonzero((fraction>1.e-5)&valid)
        if len(pick) and turn%3:
            c=pick[rng.choice(len(pick),p=(fraction[pick]+.001)/(fraction[pick]+.001).sum())]
            active=int(mask[c])
        else:active=1<<int(rng.choice(36,p=(hot+.1)/(hot+.1).sum()))
        sel=np.flatnonzero(valid&(ext>0))
        key=score[sel]+8*fraction[sel]+rng.gumbel(0,1.2,len(sel))
        subset=sel[largest(key,1200)]
        bits=mask[subset]
        for j in range(size):
            if active.bit_count()>=size:break
            hits=np.flatnonzero(((bits&active)!=0)&((bits&~active)!=0))
            if len(hits):
                active|=int(bits[rng.choice(hits)])
            else:active|=1<<int(rng.integers(36))
    who=np.array([k for k in range(36) if active&(1<<k)],dtype=np.int64)
    ids=np.flatnonzero(((mask&~active)==0)&((np.abs(gain)>1e-7)|(ext>0)))
    if not len(ids):return who,ids
    # Different ranks for routes agreeing with the LP support and those adapting
    # a single existing vehicle. Include replacement routes for the donors.
    sigma=[.06,.30,.14,.72,.31,.12,.35][q]
    rank=score[ids]+np.minimum(1.,fraction[ids])*8+sigma*rng.gumbel(0,1,len(ids))
    if turn%3==1:rank+=.13*(gain[ids]+delta[ids])
    preferred=ids[largest(rank,limits[q])]
    # Guarantee some coverage for each participating vehicle.
    korder=np.argsort(-rank)
    tr=ids[korder];lab=anchor[tr]*3+np.minimum(ext[tr],2)
    order=np.argsort(lab,kind='stable')
    counts=np.bincount(lab,minlength=108)
    position=np.arange(len(tr))-np.repeat(counts.cumsum()-counts,counts)
    support=tr[order[position<5]]
    return who,np.unique(np.r_[preferred,support])
def run4(limit,seed,target):
    rng=np.random.default_rng(seed);target.mkdir(exist_ok=True)
    diag=json.loads((root/'dual/diagnosis3b.json').read_text(encoding='utf-8-sig'))
    init=rows_from(root/'stage3b'/'solution.json')
    base=evaluate(init,D);best=float(base.sum())
    assert abs(best-diag['solution'])<1e-6
    save(init,best,target)
    rows,values=archive(init)
    print('initial library',len(rows),'elapsed',elapsed(),flush=True)
    def update(trial,how):
        nonlocal init,base,best,prof
        v=evaluate(trial,D)
        if v.sum()<=best+1.e-6:return False
        assert np.max(np.asarray(incidence(trial).sum(axis=1)))<=1
        print(how,'changed',int((trial!=init).any(axis=1).sum()),'gain',round(v.sum()-best,6),flush=True)
        init=trial;base=v;best=float(v.sum());save(init,best,target)
        prof=profile(init,rows,values,req,base)
        return True
    prior=None
    for part in range(15):
        if elapsed()>limit-5:break
        assert np.all(np.diff(values)<=1e-7)
        req=incidence(rows);bits=request_bits(rows)
        prof=profile(init,rows,values,req,base)
        print('part',part,'library',len(rows),'elapsed',elapsed(),flush=True)
        for rep in range(16):
            if elapsed()>limit-3:break
            cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
            result,dstar=star(init,rows,values,base,owner,anchor,mask,bits,7,48,seed+rep)
            ids,dpath=paths(init,rows,owner,anchor,ext,gain,6,10)
            trial=init.copy()
            if dpath>dstar+1e-7:
                trial[anchor[ids]]=rows[ids];what='path'
            elif dstar>1e-7:
                alter=np.flatnonzero(result>=0)
                trial[alter]=rows[result[alter]];what='donor repair'
            else:break
            if not update(trial,what):break
        if elapsed()>limit-5:break
        cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
        if prior is None:prior=.58*price+.34*np.maximum(0,np.asarray(diag['request_value']))
        pi,fee,fraction,quality,worst=price_all(req,values,cur,base,prior,anchor,min(9,max(.3,limit-elapsed()-3)),rng)
        prior=.88*pi+.12*prior
        support=fraction>1e-8
        np.savez(target/f'lp_{part}.npz',price=pi,fleet=fee,rows=rows[support],weights=fraction[support],
                 restricted_only=quality,worst_known_column=worst)
        rc=values-req.T@pi-fee
        master=(pi,fee,fraction,rc)
        residual,hot,mates,primary=guidance(init,diag,owner,pi)
        for j in range(5 if part==0 else 6):
            if elapsed()>limit-3:break
            turn=j+part
            who,ids=neighborhood(master,prof,req,values,rng,turn,hot)
            if not len(ids):continue
            bt=min(2.4 if len(who)>=30 else 1.,limit-elapsed()-1)
            cap=[36,9,13,6,12,15,10][turn%7]
            pick=direct_mip(req[:,ids],values[ids],prof[0][:,who],base[who],bt,seed+17*part+j,cap)
            if pick is None:continue
            bestrows=np.vstack((init[who],rows[ids]))[pick]
            trial=init.copy();trial[who]=assign_order(bestrows,init[who])
            update(trial,'LP-ranked unrestricted substitutions')
        if elapsed()>limit-13:break
        cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
        residual,hot,mates,primary=guidance(init,diag,owner,pi)
        mix=[.65,.45,.83,.35,.70][part%5]
        use_price=pi*mix+price*(1.-mix)
        if part%4==0 or part%4==3:
            extra=targeted(init,D,owner,use_price,residual,hot,mates,primary,seed+part,116 if part==0 else 145)
        elif part%4==1:
            starts=packets(owner,residual,mates,rng,init,hot,84)
            extra=expand(starts,owner,use_price,residual,D,seed+part,9)
        else:
            extra=release(init,D,owner,use_price,np.clip(residual/14,0,1),seed+part,78,12)
        if not len(extra):continue
        np.save(target/f'new_{part}.npy',extra)
        newvalue=evaluate(extra,D)
        print('new columns',len(extra),'best adjusted gain',np.max(newvalue-incidence(extra).T@pi-fee),flush=True)
        rows,values=compress(np.vstack([rows,extra]),np.r_[values,newvalue])
    present=incidence(init).sum(axis=1).A1>0
    report={'strict_replay_required':True,'internal_score':best,'unique_library_sets':len(rows),
        'diagnostic_source':'../dual/diagnosis3b.json','previously_unserved_from_priority':[x for x in diag['unserved_priority'] if present[x]],
        'elapsed':elapsed(),'restricted_lp_used_only_for_search':True}
    (target/'search_summary.json').write_text(json.dumps(report,indent=2))
    print('finished',report,flush=True)
if __name__=='__main__':run4(float(sys.argv[1]),int(sys.argv[2]),root/(sys.argv[3] if len(sys.argv)>3 else 'stage4'))



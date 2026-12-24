"""Stage 5: independently priced route labels, synchronized assignment of cuts,
and forward/reverse event beams. Search scores are not global objective bounds.
"""
from focus161 import *
from joins161 import join_columns
from cuts161 import cycle
from eventbeam161 import build_events
from rings161 import rings
def archive5(init,stages):
    lib=np.load(root/'library.npz')
    files=sorted(root.glob('exchange_*.npy'))
    for stage in stages:files.extend(sorted((root/stage).glob('new_*.npy')))
    extra=np.vstack([init]+[np.load(p) for p in files])
    return compress(np.vstack((lib['rows'],extra)),np.r_[lib['values'],evaluate(extra,D)])
def choose_active(init,prof,pi,fleet,hot,rng,turn):
    cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
    K=[13,17,11,21,15,18,12][turn%7]
    base=evaluate(init,D)
    slack=np.maximum(0.,cur.T@pi+fleet-base)
    weight=.09+hot*.65+np.minimum(1.,slack*.24)
    who=rng.choice(36,size=K,replace=False,p=weight/weight.sum())
    return np.sort(who)
def run5(limit,seed,target,origin='stage4'):
    rng=np.random.default_rng(seed);target.mkdir(exist_ok=True)
    diag=json.loads((root/'dual/diagnosis4.json').read_text(encoding='utf-8-sig'))
    init=rows_from(root/origin/'solution.json')
    base=evaluate(init,D);best=float(base.sum())
    if origin=='stage4':assert abs(best-diag['solution'])<1e-6
    save(init,best,target)
    stages=['stage3','stage3b','stage4']
    if origin!='stage4':stages.append(origin)
    rows,values=archive5(init,stages)
    print('initial sets',len(rows),'elapsed',elapsed(),flush=True)
    prior=np.load(root/'stage4'/'lp_14.npz')['price']
    def update(trial,reason):
        nonlocal init,base,best,prof
        v=evaluate(trial,D)
        if v.sum()<=best+1.e-6:return False
        assert np.max(np.asarray(incidence(trial).sum(axis=1)))<=1
        print(reason,'changed',int((trial!=init).any(axis=1).sum()),'gain',round(v.sum()-best,6),flush=True)
        init=trial;base=v;best=float(v.sum());save(init,best,target)
        prof=profile(init,rows,values,req,base)
        return True
    def repair(repeat):
        nonlocal prof
        for rep in range(repeat):
            if elapsed()>limit-2:break
            cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
            result,dstar=star(init,rows,values,base,owner,anchor,mask,bits,8,48,seed+rep)
            ids,dpath=paths(init,rows,owner,anchor,ext,gain,7,12)
            trial=init.copy()
            if dpath>dstar+1e-7:
                trial[anchor[ids]]=rows[ids];what='path'
            elif dstar>1e-7:
                alter=np.flatnonzero(result>=0)
                trial[alter]=rows[result[alter]];what='synchronous donor repair'
            else:
                handoff,profit_delta=rings(init,rows,owner,anchor,ext,gain,price,48,2,7,seed+rep)
                if profit_delta<1e-6:break
                trial[anchor[handoff]]=rows[handoff]
                what='closed transfer ring'
            if not update(trial,what):break
    req=incidence(rows);bits=request_bits(rows)
    prof=profile(init,rows,values,req,base)
    repair(9)
    for part in range(30):
        if elapsed()>limit-4:break
        print('part',part,'sets',len(rows),'elapsed',round(elapsed(),3),flush=True)
        cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
        pi,fee,fraction,quality,worst=price_all(req,values,cur,base,prior,anchor,min(6,max(.35,limit-elapsed()-2)),rng)
        prior=.91*pi+.09*prior
        support=fraction>1e-8
        np.savez(target/f'lp_{part}.npz',price=pi,fleet=fee,rows=rows[support],weights=fraction[support],
                 restricted_only=quality,worst_known_column=worst)
        rc=values-req.T@pi-fee
        master=(pi,fee,fraction,rc)
        residual,hot,mates,primary=guidance(init,diag,owner,pi)
        slack=np.maximum(0.,cur.T@pi+fee-base)
        hot=np.clip(hot*.6+slack*.15,0.,1.)
        # Alternate full pool and smaller LP-supported active neighborhoods.
        if part>0:
            for j in range(4):
                if elapsed()>limit-3:break
                turn=j+part
                who,ids=neighborhood(master,prof,req,values,rng,turn,hot)
                if not len(ids):continue
                bt=min(2.4 if len(who)>=30 else 1.3,limit-elapsed()-1)
                cap=[36,9,13,6,12,15,10][turn%7]
                pick=direct_mip(req[:,ids],values[ids],prof[0][:,who],base[who],bt,seed+17*part+j,cap)
                if pick is None:continue
                bestrows=np.vstack((init[who],rows[ids]))[pick]
                trial=init.copy();trial[who]=assign_order(bestrows,init[who])
                update(trial,'LP neighborhood')
        if elapsed()>limit-12:break
        cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
        residual,hot0,mates,primary=guidance(init,diag,owner,pi)
        use_price=pi*.73+price*.27
        kind=[0,1,2,1,0,2,3,1,2,0][part%10]
        if kind==0:
            extra=join_columns(init,rows,values,req,pi,fee,rng,seed+part,[5.5,8.,10.][part%3])
        elif kind==1:
            pieces=[]
            for t in range(3):
                if elapsed()>limit-4:break
                turn=3*part+t
                active=choose_active(init,prof,pi,fee,hot,rng,turn)
                V=[4,5,4,3,4][turn%5]
                pivot=rng.uniform(25.,85.)
                trial,arcs,stats=cycle(init,use_price,prof[1],active,pivot,V,2,1.1,seed+turn)
                print('pivot',round(pivot,2),'vehicles',len(active),'alternatives',stats[0],
                      'exchanged ends',stats[1],'gain',round(stats[2],4),flush=True)
                update(trial,'cut-flow MIP')
                pieces.append(arcs)
            if not pieces:break
            extra=np.vstack(pieces)
        elif kind==2:
            extra=build_events(init,use_price,owner,hot,residual,rng,seed+100*part,105,74)
            print('both directions',len(extra),flush=True)
        else:
            extra=targeted(init,D,owner,use_price,residual,hot,mates,primary,seed+part,130)
        if not len(extra):continue
        newvalue=evaluate(extra,D)
        newreq=incidence(extra)
        assert newreq.data.max()==1
        np.save(target/f'new_{part}.npy',extra)
        print('new',len(extra),'best priced surplus',round(float(np.max(newvalue-newreq.T@pi-fee)),5),flush=True)
        rows,values=compress(np.vstack([rows,extra]),np.r_[values,newvalue])
        req=incidence(rows);bits=request_bits(rows)
        prof=profile(init,rows,values,req,base)
        repair(12)
    present=incidence(init).sum(axis=1).A1>0
    info=dict(strict_replay_required=True,internal_score=best,unique_library_sets=len(rows),
              diagnostic_source='../dual/diagnosis4.json',priority_served=[x for x in diag['unserved_priority'] if present[x]],
              elapsed=elapsed(),restricted_lp_used_only_for_search=True)
    (target/'search_summary.json').write_text(json.dumps(info,indent=2))
    print('finished',info,flush=True)
if __name__=='__main__':
    run5(float(sys.argv[1]),int(sys.argv[2]),root/(sys.argv[3] if len(sys.argv)>3 else 'stage5'),
         sys.argv[4] if len(sys.argv)>4 else 'stage4')


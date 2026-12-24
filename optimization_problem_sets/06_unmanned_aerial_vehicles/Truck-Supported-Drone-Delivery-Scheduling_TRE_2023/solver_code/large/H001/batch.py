"""Joint pricing of bundles of one or two deliveries across two windows.
Windows are rebuilt as independent variable-length truck/drone schedules.
Every best pair is re-encoded and submitted to the original strict checker."""
import itertools
from sites import *
def tune(rr,oo,ll,guards=(.25,0.,.8),P=44):
    initial=best=cost(rr,oo,ll)
    for k in range(2):
        r=rr[k];o=oo[k];l=ll[k]
        cand=np.full((l+1,P),-1,np.int32);cand[0,0]=0;cand[-1,0]=len(T)-1
        for i in range(1,l):
            score=.14*T[r[i]]+1.18*(T[r[i-1]]+T[r[i+1]])
            for h in range(2):
                c=o[i-1,h];e=o[i,h]
                if c==e:continue
                if c>=0:score+=.83*F[:,c]
                if e>=0:score+=.83*F[:,e]
            score[[0,len(T)-1]]=np.inf
            score[r[i]]=-1.
            cand[i]=np.argsort(score)[:P]
        weights=np.array([0.,.05,.12,.2,.3,.5,.8,1.1,1.4,1.7,2.,3.,6.,20.,100.])
        for guard in guards:
            out=refine(r,o,int(l),T,F,due,cand,weights,guard)
            old=rr[k]
            rr[k]=out
            actual=cost(rr,oo,ll)
            if actual<best-1e-8:best=actual
            else:rr[k]=old
    return best-initial
def offers(rr,oo,ll,rng,iteration):
    z=encode(rr,oo,ll)
    t=z['clocks']
    actual=np.zeros(len(due))
    truck=np.zeros(len(due),int)
    for k,h,u,c in z['send'].T:
        truck[c]=k;actual[c]+=.83*F[u,c]+1.95*z['late'][k,c]
    for k,h,v,c in z['get'].T:actual[c]+=.83*F[v+1,c]
    dem=a['demand'];loads=np.bincount(truck,dem,minlength=2)
    blocks=[[],[]]
    rate={};customers={};bundles={}
    for k in range(2):
        sync=checkpoints(oo[k],ll[k])
        for ix,i in enumerate(sync[:-1]):
            ends=[]
            for j in sync[ix+1:]:
                cs=jobs(oo[k],i,j)
                if len(cs)>6:break
                if len(cs)>=1:ends.append((j,cs))
            if not ends:continue
            sel=[ends[0],ends[-1],ends[int(rng.integers(len(ends)))]]
            for j,cs in sel:
                key=(int(i),int(j),k)
                if key in customers:continue
                idx=rr[k][i:j+1]
                est=(.83*(F[idx[:-1]]+F[idx[1:]])+1.95*np.maximum(0,t[k,idx[:-1],None]+F[idx[:-1]]-due)).min(0)
                # A new insertion may use fresh stops, so estimate also the cost
                # of launching from and recovering next to one existing stop.
                cheap=(1.66*F[idx]+1.95*np.maximum(0,t[k,idx,None]+F[idx]-due)).min(0)+.23
                rate[key]=np.minimum(est,cheap)-actual
                customers[key]=cs
                bundles[key]=[()] + [(int(c),) for c in cs]+list(itertools.combinations(map(int,cs),2))
                blocks[k].append(key)
    best={}
    for L in blocks[0]:
        for R in blocks[1]:
            if min(rate[L][customers[R]].min(),rate[R][customers[L]].min())>.65:continue
            def pairs(src,dst):
                return [(x,sum(int(dem[u])for u in x),sum(rate[dst][u] for u in x))for x in bundles[src] if len(x)==0 or sum(rate[dst][u] for u in x)<1.3]
            left=pairs(L,R);right=pairs(R,L)
            for x,dx,ex in left:
                for y,dy,ey in right:
                    if not x and not y:continue
                    if len(customers[L])-len(x)+len(y)>7 or len(customers[R])-len(y)+len(x)>7:continue
                    if loads[0]-dx+dy>197 or loads[1]+dx-dy>197:continue
                    if ex+ey>1.1:continue
                    val=ex+ey+rng.uniform(0,.28)
                    if (x,y) not in best or val<best[x,y][0]:
                        best[x,y]=(val,L,R,x,y)
    return sorted(best.values()),customers
def simplify(rr,oo,ll,rng,B,deadline):
    initial=best=cost(rr,oo,ll)
    for k in rng.permutation(2):
        cp=checkpoints(oo[k],ll[k])
        for left in reversed(cp[:-1]):
            if time.monotonic()>deadline:return best-initial
            possible=[]
            for hi in checkpoints(oo[k],ll[k]):
                if hi<=left:continue
                ts=jobs(oo[k],left,hi)
                if len(ts)>8:break
                if len(ts)>=1:possible.append((hi,ts))
            if not possible:continue
            hi,ts=possible[int(rng.integers(len(possible)))]
            sites=candidates(rr[k],ll[k],left,hi,ts,int(rng.integers(3,11)),rng)
            length,diff=step(rr[k],oo[k],int(ll[k]),int(left),int(hi),sites,ts,T,F,due,B,float(rng.uniform(.55,1.6)),float(rng.uniform(.0,.7)),0.)
            if diff<-1e-9:
                ll[k]=length;best+=diff
    return best-initial
def search(seconds,seed,B,run):
    rng=np.random.default_rng(seed)
    start=time.monotonic()
    stop=start+seconds-5
    def elapsed():return round(time.monotonic()-start,2)
    answer=baseline()
    rr,oo,ll=decode(readfile(ROOT/'candidate.json'))
    assert abs(cost(rr,oo,ll)-answer)<1e-7
    def persist(method):
        nonlocal answer
        value=cost(rr,oo,ll)
        if value<answer-1.e-8:
            answer=save(encode(rr,oo,ll),method,seed,run)
            assert abs(answer-value)<1e-7
            print(elapsed(),'strict',method,answer,ll,flush=True)
    print(elapsed(),'initial',answer,ll,flush=True)
    tune(rr,oo,ll,P=74)
    persist('Multiple timing labels per stop for both full routes')
    for it in range(24):
        if time.monotonic()>stop:break
        tests,customer_sets=offers(rr,oo,ll,rng,it)
        print(elapsed(),'plans',it,len(tests),answer,flush=True)
        improved=False
        for num,(val,L,R,x,y) in enumerate(tests):
            if time.monotonic()>stop:break
            r=[a.copy() for a in rr];o=[a.copy() for a in oo];l=ll.copy()
            saving=0.
            trials=[(L,x,y),(R,y,x)]
            if len(x)<len(y) or (len(x)==len(y) and rng.random()<.5):trials.reverse()
            for slot,(key,rem,add) in enumerate(trials):
                i,j,k=key
                subset=sorted((set(map(int,customer_sets[key]))-set(rem))|set(add))
                ts=np.array(subset,np.int32)
                sites=candidates(r[k],l[k],i,j,ts,3+it%5,rng)
                credit=(3. if add else 0.) if slot==0 else saving
                length,diff=step(r[k],o[k],int(l[k]),i,j,sites,ts,T,F,due,B,[1.,.7,1.2][it%3],[.1,.45,0.][it%3],float(credit))
                if diff>=credit-1e-8:break
                l[k]=length;saving-=diff
            else:
                if saving<=1e-7:continue
                actual=cost(r,o,l)
                assert abs(answer-actual-saving)<1e-7
                print(elapsed(),'bundle',num,L,R,x,y,saving,flush=True)
                rr,oo,ll=r,o,l
                improved=True
                persist('Cross-team bundles with variable-length joint flight rescheduling')
                break
        if time.monotonic()>stop:break
        simplify(rr,oo,ll,rng,260,stop)
        tune(rr,oo,ll,P=54)
        persist('Beam polishing plus global fixed-template stop retuning')
        if it>5 and not improved:break
    print(elapsed(),'exit',answer,flush=True)
if __name__=='__main__':search(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])

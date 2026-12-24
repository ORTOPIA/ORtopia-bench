"""Fuse complete layouts by hardware-conflict components, then repair the full temporal path."""
from layouts import *
from flip161 import topology,pack,unpack,orient

@njit
def crossover(X,Y,G,D,C,maxbits):
    # For each layer, taking one gate from Y may force other gates to
    # switch as well. Components of this conflict graph can switch independently.
    n=1<<maxbits
    pool=np.empty((80,n,30),np.int64);sz=np.empty(80,np.int64)
    dp=np.zeros((80,n));back=np.empty((80,n),np.int64)
    labels=np.empty(36,np.int64);group=np.empty(15,np.int64)
    active=np.empty(15,np.bool_);ids=np.empty(15,np.int64)
    for t in range(80):
        for g in range(15):
            group[g]=g;active[g]=False
            for q in G[t,g]:
                labels[X[t,q]]=g
                if X[t,q]!=Y[t,q]:active[g]=True
        for g in range(15):
            for q in G[t,g]:
                a=group[g];b=group[labels[Y[t,q]]]
                if a!=b:
                    for k in range(15):
                        if group[k]==b:group[k]=a
        ids[:]=-1;cnt=0
        for g in range(15):
            h=group[g]
            if active[g] and ids[h]<0:
                ids[h]=cnt if cnt<maxbits else np.random.randint(maxbits);cnt+=1
        sz[t]=1<<min(cnt,maxbits)
        for j in range(sz[t]):
            for g in range(15):
                h=ids[group[g]]
                use=h>=0 and ((j>>h)&1)>0
                for q in G[t,g]:pool[t,j,q]=Y[t,q] if use else X[t,q]
            dp[t,j]=layer_cost(G[t],pool[t,j],C)
            if t:
                val=1e30;at=0
                for i in range(sz[t-1]):
                    v=dp[t-1,i]+mv(pool[t-1,i],pool[t,j],D)
                    if v<val-1.e-10:val=v;at=i
                back[t,j]=at;dp[t,j]+=val
    j=np.argmin(dp[79,:sz[79]])
    optimum=dp[79,j];out=np.empty_like(X)
    for t in range(79,-1,-1):
        out[t]=pool[t,j]
        if t:j=back[t,j]
    return out,optimum,np.sum(sz)
@njit
def mutate(w,G,D,C,M,edges,TM,sites,seed,steps,temp,spread,tilt):
    np.random.seed(seed)
    cost=np.empty((15,36,36));flip=np.empty((15,36,36),np.bool_)
    QD=np.zeros((30,36));ass=np.zeros(15,np.int64);pot=np.zeros(15)
    out=w.copy()
    # Each window shares one spatial distortion across all of its layers.
    DR=np.empty_like(D)
    row=np.exp(np.random.uniform(-spread,spread))
    col=np.exp(np.random.uniform(-spread,spread))
    for i in range(36):
        for j in range(36):DR[i,j]=.37*(row*abs(i//6-j//6)+col*abs(i%6-j%6))
    windows=np.zeros(80,np.bool_)
    asp=np.random.randint(2,6)
    for _ in range(asp):
        a=np.random.randint(80);b=min(80,a+np.random.randint(4,17))
        windows[a:b]=True
    # A small group of logical labels is encouraged to migrate together.
    qmask=np.random.random(30)<np.random.uniform(.1,.55)
    hot=sites[np.random.randint(30)]
    for step in range(steps):
        cool=1-step/steps
        for ix in range(80):
            t=ix if step%2==0 else 79-ix
            if not windows[t]:continue
            for q in range(30):
                for s in range(36):
                    z=0.
                    if t>0:z+=DR[out[t-1,q],s]
                    if t<79:z+=DR[out[t+1,q],s]
                    z+=temp*cool*np.random.random()
                    if qmask[q]:z+=tilt*cool*D[hot,s]
                    QD[q,s]=z
            data_slot(G[t],C,QD,edges,cost,flip)
            val=1.e30
            for h in range(-1,min(len(M),8)):
                T=TM[t] if h==-1 else M[h]
                z=solve_lsa(T,cost,pot,ass)
                if z<val-1e-10:
                    val=z;read_slot(G[t],T,flip,ass,out[t])
    return out
@njit
def restricted_response(w,G,D,C,M,edges,TM,rounds):
    cost=np.empty((15,36,36));flip=np.empty((15,36,36),np.bool_)
    QD=np.zeros((30,36));ass=np.zeros(15,np.int64);pot=np.zeros(15)
    for it in range(rounds):
        for t in np.random.permutation(80):
            total=layer_cost(G[t],w[t],C)
            QD[:]=0
            for h in (t-1,t+1):
                if 0<=h<80:
                    total+=mv(w[t],w[h],D)
                    for q in range(30):
                        for a in range(36):QD[q,a]+=D[w[h,q],a]
            data_slot(G[t],C,QD,edges,cost,flip)
            for z in range(-1,min(6,len(M))):
                T=TM[t] if z==-1 else M[z]
                value=solve_lsa(T,cost,pot,ass)
                if value<total-1e-9:
                    total=value;read_slot(G[t],T,flip,ass,w[t])
def run(seconds=120,seed=172):
    top=time.monotonic();stop=top+seconds
    checkpoint(status='running',algorithm='Incumbent fusion with alternative layouts by per-layer hardware conflict components, temporal DP, and sparse orientation repair.',
               next_round='Search for stronger lower certificates from orientation-sensitive cuts and nonuniform crossing prices.')
    best=incumbent();hx=score(best)['holes'];base,C=costs(hx)
    M=matchings(hx);edges=edge_pool(M);sites=np.sort(best[0]);dd=.37*D
    tm=template_list(best,G,M);topo=topology();rng=np.random.default_rng(seed)
    population=[best.copy()]
    for u in state()['history']:
        v=np.array(json.loads((ROOT/u['candidate']).read_bytes())['decisions']['layout'])
        if score(v)['holes']==hx:population.append(v)
    if (ROOT/'projection_repaired.json').exists():
        y=np.array(json.loads((ROOT/'projection_repaired.json').read_bytes())['decisions']['layout'])
        population.append(lift(y,G,dd,C,M,edges,.8,0.))
    it=0;improvements=0;states=0;bestval=score(best)['objective']
    while time.monotonic()<stop-5:
        w=population[int(rng.integers(len(population)))] if it%3 else best
        y=mutate(w,G,dd,C,M,edges,tm,sites,int(rng.integers(2**30)),int(rng.integers(2,6)),float(rng.uniform(.05,.72)),float(rng.uniform(.06,.56)),float(rng.uniform(.0,1.7)))
        restricted_response(y,G,dd,C,M,edges,tm,int(rng.integers(1,5)))
        for parent in (w,best):
            z,v,n=crossover(parent,y,G,dd,C,7)
            states+=int(n)
            check=score(z)['objective']
            assert abs(v+80*base-check)<1.e-6
            assert check<score(parent)['objective']+1.e-7
            if not np.array_equal(parent,z):
                W=pack(z)
                value,forced=orient(W,*topo,C,dd,True)
                candidate=unpack(W)
                assert abs(score(candidate)['objective']-value-80*base)<1.e-6
                restricted_response(candidate,G,dd,C,M,edges,tm,2)
                if score(candidate)['objective']<bestval-1e-8:
                    exact_response(candidate,G,dd,C,M,edges,4,0,80)
                    best=candidate.copy();tm=template_list(best,G,M)
                    bestval=score(best)['objective'];improvements+=1
                    commit(best,'conflict component fusion and reorientation')
                if not np.array_equal(w,candidate) and score(candidate)['objective']<score(y)['objective'] and rng.random()<.5:y=candidate
        if score(y)['objective']<bestval+12. and np.count_nonzero(y!=best)>=10:
            population.append(y.copy())
            if len(population)>18:population.pop(int(rng.integers(1,len(population)-1)))
        it+=1
        if it%80==1:
            print('fusion',it,len(population),improvements,bestval,round(time.monotonic()-top,2),flush=True)
            checkpoint(fusions=it,active_best=bestval)
    note('conflict component fusion',fusions=it,layer_states=states,improvements=improvements,seconds=time.monotonic()-top)
    checkpoint(status='analysis',active_best=state()['hi'])
if __name__=='__main__':run(*[int(v) for v in sys.argv[1:]])


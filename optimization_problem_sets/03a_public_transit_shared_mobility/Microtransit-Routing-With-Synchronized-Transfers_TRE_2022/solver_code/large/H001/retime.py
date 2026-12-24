"""Local exact schedule recomputation after changing existing passenger paths."""
from replay import *
from waypoints import polish
def search(plan,maxlinks=2,retain=False):
    paths=plan['routes']
    sol,diag=parse_state(plan)
    sol=sol['decisions']
    tv=sol['vehicle_time']
    rides=list(zip(*sol['rides']))
    active=[set() for k in range(K)]
    for r,trip in enumerate(plan['plans']):
        stops=[P[r]]+trip[1::2]+[D[r]]
        for k,a,b in zip(trip[::2],stops,stops[1:]):
            active[k].update([a,b])
    valid=[set(x) for x in paths]
    at=[[k for k in range(K) if i in valid[k]] for i in range(N)]
    def proposals(r):
        p,d=P[r],D[r]
        baseline=sum(C[i][j] for rr,k,i,j in rides if rr==r)+3*tv[plan['plans'][r][0]][p]
        def dfs(k,i,seen,cost,trip):
            start=paths[k].index(i)
            for j in paths[k][start+1:-1]:
                if j in seen:return
                cost+=C[i][j]
                if cost>baseline+90:return
                if j==d:
                    if trip!=plan['plans'][r]:yield trip
                    return
                seen=seen|{j};i=j
                if len(trip)<2*maxlinks+1:
                    for nxt in at[j]:
                        if nxt!=k:yield from dfs(nxt,j,seen,cost,trip+[j,nxt])
        for k in at[p]:
            yield from dfs(k,p,{p},0,[k])
    best=diag['objective'];out=plan;count=0
    for r in range(R):
        for trip in proposals(r):
            old=plan['plans'][r]
            new=plan['plans'].copy()
            new[r]=trip
            trial=[list(x) for x in paths]
            base=[P[r]]+old[1::2]+[D[r]]
            for k,i,j in zip(old[::2],base,base[1:]):
                necessary=set()
                for s,p in enumerate(new):
                    stops=[P[s]]+p[1::2]+[D[s]]
                    for t,x,y in zip(p[::2],stops,stops[1:]):
                        if t==k:necessary.update([x,y])
                trial[k]=[x for x in trial[k] if x not in (i,j) or x in necessary]
            for routes in ([trial,paths] if retain else [trial]):
                proposal=dict(routes=routes,plans=new)
                count+=1
                try:_,detail=parse_state(proposal)
                except (AssertionError,ValueError):continue
                if detail['objective']<best:
                    best=detail['objective'];out=proposal
    print('retime',count,'best',best,flush=True)
    return out,best

if __name__=='__main__':
    state=json.loads((HERE/sys.argv[1]).read_text())
    initial=parse_state(state)[1]['objective']
    score=initial
    for i in range(int(sys.argv[2]) if len(sys.argv)>2 else 1):
        state,new=search(state)
        if new>=score:break
        state,score=polish(state)
    if score<initial:
        save(state,'Reassign passengers to compatible segments with up to two transfers; reoptimize overlap times and pass-through nodes')


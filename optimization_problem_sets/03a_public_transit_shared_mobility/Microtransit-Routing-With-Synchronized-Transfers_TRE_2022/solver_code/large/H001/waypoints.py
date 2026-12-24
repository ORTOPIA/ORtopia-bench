"""Add a useful pass-through stop when asymmetric, nonmetric arcs allow improvements."""
from replay import *
def polish(state):
    while True:
        arr,diag=parse_state(state)
        rides=list(zip(*arr['decisions']['rides']))
        best=diag['objective']
        picked=None
        for k,path in enumerate(state['routes']):
            for g,(i,j) in enumerate(zip(path,path[1:])):
                load=sum(Q[r] for r,b,src,dst in rides if (k,i,j)==(b,src,dst))
                for v in range(N):
                    if v in path:continue
                    dt=T[i][v]+T[v][j]-T[i][j]
                    dc=(2+load)*(C[i][v]+C[v][j]-C[i][j])
                    if dt>=0 and dc>=2*dt:continue
                    trial=dict(routes=state['routes'].copy(),plans=state['plans'])
                    trial['routes'][k]=path[:g+1]+[v]+path[g+1:]
                    try:
                        _,test=parse_state(trial)
                    except (ValueError,AssertionError):
                        continue
                    if test['objective']<best:
                        picked=trial;best=test['objective']
        if picked is None:return state,best
        state=picked
if __name__=='__main__':
    state=json.loads((HERE/sys.argv[1]).read_text())
    state,value=polish(state)
    path=HERE/('post_'+str(value)+'.json')
    if not path.exists():path.write_text(json.dumps(state),encoding='utf-8')
    print('post',path.name)
    save(state,'Joint route and exchange search followed by pass-through stop insertion on the asymmetric matrices')


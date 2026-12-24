from base174 import *
import math
def unpack(f):
    x=load(f)
    alloc=x['quantity'].astype(np.int32)
    orders=x['orders'].astype(np.int32)
    visits=np.zeros((S,R),np.int32)
    for r in range(R):np.add.at(visits[:,r],rack,(alloc[r]>0)*H)
    assert np.array_equal(x['duration'],visits.T)
    def read(k,v):
        paths=np.zeros((len(v),v.shape[1]+1),np.int32)
        for j,active in enumerate(v):
            L=np.flatnonzero(active)
            ids=L[np.argsort(x[k+'_rank'][j,L+1])]
            paths[j,0]=len(ids);paths[j,1:len(ids)+1]=ids
        return paths
    routes=read('robot',x['robots_at'])
    picks=read('picker',x['pickers_at'])
    seq=read('sequence',x['robots_at'].T)
    return orders,alloc,visits,routes,picks,seq
def blank():
    nv=R*S
    return (np.zeros(nv,np.int32),np.zeros(nv,np.int32),np.zeros(nv,np.int32),
        np.zeros(nv,np.int32),np.zeros(nv,np.int32),np.zeros(nv,np.int32),
        np.zeros(R,np.int32),np.zeros(P,np.int32))
env=(dr.astype(np.int32),dp.astype(np.int32),fr.astype(np.int32),fp.astype(np.int32))
@njit
def evaluate(v,ro,po,seq,work,env,tau=6.):
    dr,dp,fr,fp=env
    deg,nextR,nextP,Q,t,start,er,ep=work
    n=0;tail=0;total=0;distP=0;distR=0
    # Reset active vertices only. Every active operation occurs on
    # exactly one robot chain and one picker chain.
    for r in range(R):
        prev=-1
        er[r]=fr[r,-1]
        for h in range(1,ro[r,0]+1):
            u=ro[r,h];ix=u*R+r
            nextR[ix]=-1;nextP[ix]=-1
            deg[ix]=1;t[ix]=0
            if prev<0:
                t[ix]=fr[r,u];deg[ix]=0;distR+=t[ix]
            else:
                nextR[prev]=ix;distR+=dr[prev//R,u]
            prev=ix;n+=1
        if prev>=0:distR+=dr[prev//R,-1]
    for p in range(P):
        prev=-1
        for h in range(1,po[p,0]+1):
            u=po[p,h]
            for j in range(1,seq[u,0]+1):
                ix=u*R+seq[u,j]
                if prev<0:
                    t[ix]=max(t[ix],fp[p,u]);distP+=fp[p,u]
                    if not deg[ix]:Q[tail]=ix;tail+=1
                else:
                    nextP[prev]=ix;deg[ix]+=1
                    if j==1:distP+=dp[prev//R,u]
                prev=ix
        if prev>=0:distP+=dr[prev//R,-1]
    # Robot-first vertices with a picker predecessor have positive
    # indegree, so the initial queue above is complete.
    head=0
    for h in range(n):
        if head>=tail:return 1.e10,100000,0,0
        ix=Q[head];head+=1;u=ix//R;r=ix%R
        st=t[ix];start[ix]=st
        at=st+v[u,r]
        total+=at
        y=nextR[ix];x=nextP[ix]
        if y>=0:
            t[y]=max(t[y],at+dr[u,y//R]);deg[y]-=1
            if deg[y]==0:Q[tail]=y;tail+=1
        else:er[r]=at+dr[u,-1]
        if x>=0:
            t[x]=max(t[x],at+dp[u,x//R]);deg[x]-=1
            if deg[x]==0:Q[tail]=x;tail+=1
    obj=er.max()
    m=0.
    for r in range(R):
        m+=math.exp((er[r]-obj)/tau)
    val=obj+tau*math.log(m)+.000016*total+.010*distP+.002*distR
    return val,obj,distP,distR
def encode(state,name):
    orders,alloc,v,ro,po,seq=state
    work=blank()
    cost,obj,dist,rd=evaluate(v,ro,po,seq,work,env)
    assert obj<100000
    est=work[5].reshape(S,R);E=work[6]
    z,ix=empty()
    z[ix['orders']]=orders;z[ix['quantity']]=alloc;z[ix['uses']]=(alloc>0)
    z[ix['duration']]=v.T;z[ix['robots_at']]=(v.T>0)
    bypick=np.zeros((P,S),np.int32)
    for p in range(P):
        a0=po[p,1:1+po[p,0]]
        bypick[p,a0]=1
        for u in a0:z[ix['picker_arrival'][p,u+1]]=est[u,seq[u,1]]
        z[ix['picker_arrival'][p,-1]]=fp[p,-1]
        if len(a0)>0:
            u=a0[-1];r=seq[u,seq[u,0]]
            z[ix['picker_arrival'][p,-1]]=est[u,r]+v[u,r]+dp[u,-1]
    z[ix['pickers_at']]=bypick
    start=np.where(v>0,est,0)
    z[ix['start']]=start.T;z[ix['last_service']]=(start+v).max(axis=1)
    z[ix['robot_arrival'][:,1:-1]]=start.T
    z[ix['robot_arrival'][:,-1]]=E
    z[ix['makespan']]=obj
    for key,paths,width in [('robot',ro,S),('picker',po,S),('sequence',seq,R)]:
        graph=arcs(width)
        for j,q in enumerate(paths):
            part=q[1:1+q[0]]
            assert len(np.unique(part))==len(part)
            idx=np.r_[0,part+1,width+1]
            z[ix[key+'_arc'][j,graph[idx[:-1],idx[1:]]]]=1
            z[ix[key+'_rank'][j,idx]]=np.arange(len(idx))
            z[ix[key+'_count'][j]]=len(part)
    index=np.flatnonzero(z);value=z[index]
    np.savez_compressed(here/(name+'.npz'),index=index,value=value)
    payload=dict(decisions=dict(index=index.tolist(),value=value.tolist()))
    (here/(name+'.json')).write_text(json.dumps(payload,separators=(',',':')))
    print(name,cost,obj,E,dist,rd,flush=True)
    return int(obj)
def strict(name):
    out=here/(name+'_check.json')
    cmd=[sys.executable,'-B',str(check),'--scale','large','--instance',str(src/'instance.json'),'--strict','--solution',str(here/(name+'.json')),'--output',str(out)]
    p=subprocess.run(cmd,capture_output=True,text=True);print(p.stdout[-1200:],p.stderr[-600:],flush=True)
    if p.returncode:raise RuntimeError('public validation failed')
    result=json.loads(out.read_bytes())
    assert result['passed'] and result['strict']
    return result
if __name__=='__main__':
    x=unpack(here/'server160.npz')
    val=encode(x,'init')
    strict('init')

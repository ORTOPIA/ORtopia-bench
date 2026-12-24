"""P0177 truck-robot synchronization, complete metric problem with p=1.

The exactly-once form is WLOG. A connected cycle of distinct operation
boundaries has at least one visit to each customer. Keep each boundary visit
and one visit to every other customer; omit duplicate internal visits.
Deleting interior visits never increases time (metric travel plus service);
a robot with no customer just rides on the truck.

On up to 12 customers use exhaustive subset DP; for larger sets, a directed
truck path carries at most one overlapping robot job on each arc. Commodity
flows encode consecutive truck arcs overlapping a flight. Charge the excess
of that flight's time above those arcs' truck time once, at rendezvous.
"""
import functools,itertools,json,math,sys,time
from pathlib import Path

class Problem:
    def __init__(self,data):
        self.data=data
        p=data['parameters']
        assert p['p']==1 and len(data['sets']['K'])==1
        assert all(p[k]>0 for k in ('v_truck','v_robot','t_s','t_l','t_u'))
        self.c=[p['v_0']]+list(data['sets']['N_c'])
        assert set(self.c)==set(data['sets']['V']) and len(set(self.c))==len(self.c)
        self.n=len(self.c)-1; self.c.append(self.c[0])
        d=[[p['distance_matrix_completed'][a][b] for b in self.c] for a in self.c]
        for i,j,k in itertools.product(range(self.n+1),repeat=3):
            assert d[i][i]==0 and d[i][j]>=0 and d[i][j]<=d[i][k]+d[k][j]+1.e-12
        self.service=p['t_s'];self.overhead=p['t_l']+p['t_u']+p['t_s']
        self.t=[[v*3600/p['v_truck'] for v in row]for row in d]
        self.r=[[v*3600/p['v_robot'] for v in row]for row in d]
        self.td=[[v+(0 if j in (0,self.n+1) else self.service) for j,v in enumerate(row)]for row in self.t]

    def validate(self,route):
        ops=[]
        for s,H,r,e in route:
            path=[s]+H+[e]
            truck=sum(self.t[i][j] for i,j in zip(path,path[1:]))+self.service*(len(H)+int(e not in (0,self.n+1)))
            robot=self.r[s][r]+self.r[r][e]+self.overhead if r else 0.
            ops.append(dict(start=self.c[s],end=self.c[e],truck=[self.c[i] for i in H],robot=[self.c[r]] if r else [],
                            truck_duration=truck,robot_duration=robot,cost=max(truck,robot)))
        out=dict(objective_value=sum(o['cost'] for o in ops),operations=ops)
        from model_constraints import check_solution
        check=check_solution(self.data,out)
        assert check['passed'],check
        Path('candidate.json').write_text(json.dumps(out,ensure_ascii=False))
        return out['objective_value']

def subset(P,deadline):
    start=time.monotonic()
    n=P.n;A=(1<<n)-1
    bits=[tuple(i+1 for i in range(n) if m>>i&1)for m in range(A+1)]
    b=[0]+[1<<i for i in range(n)]
    td=P.td;R=P.r;hh=P.overhead
    @functools.lru_cache(None)
    def truck(i,j,M):
        """Shortest truck operation from i through M to j including service at j."""
        if not M:return td[i][j],0
        return min((td[i][k]+truck(k,j,M^b[k])[0],k)for k in bits[M])
    flights={}
    for i in range(n+1):
        for j in range(n+1):
            if i==j and i:continue
            best=[None]*(A+1)
            flights[i,j]=best
            rr=[R[i][r]+R[r][j]+hh for r in range(n+1)]
            M=A^b[i]^b[j]
            while M:
                t=truck(i,j,M)[0]
                for r in bits[M]:
                    if rr[r]>=t:continue
                    z=max(rr[r],truck(i,j,M^b[r])[0])
                    if z<t:
                        t=z;best[M]=(z,r)
                M=(M-1)&(A^b[i]^b[j])
        if time.monotonic()>deadline-2:raise TimeoutError
    print('flight table complete',truck.cache_info(),time.monotonic()-start,flush=True)

    @functools.lru_cache(None)
    def val(i,U):
        # A complete single operation is possible, returning to depot.
        t=truck(i,0,U)[0];j=0;M=U;r=0
        z=flights[i,0][U]
        if z:t,r=z
        for k in bits[U]:
            left=U^b[k];options=flights[i,k]
            # Split robot-free operations into ordinary one-arc moves.
            alt=td[i][k]+val(k,left)[0]
            if alt<t:t,j,M,r=alt,k,0,0
            m=left
            while m:
                z=options[m]
                if z:
                    alt=z[0]+val(k,left^m)[0]
                    if alt<t:t,j,M,r=alt,k,m,z[1]
                m=(m-1)&left
        return t,j,M,r
    opt=val(0,A)[0]
    print('states',val.cache_info(),'objective',opt,'time',time.monotonic()-start,flush=True)
    U=A;i=0;route=[]
    while True:
        cost,j,M,r=val(i,U)
        H=M^b[r];path=[];startnode=i
        while H:
            i=truck(i,j,H)[1];path.append(i);H^=b[i]
        route.append((startnode,path,r,j))
        U^=M^b[j]
        if j==0:break
        i=j
    assert U==0
    ub=P.validate(route)
    assert abs(ub-opt)<1.e-8
    return dict(lower_bound=ub,upper_bound=ub,exact_equality=True,
            method='Exhaustive operation subset DP with metric shortcutting, shortest truck paths and every optional single robot visit. Replayed with model_constraints.')
    
def paths(P,deadline):
    import gurobipy as gp
    G=gp.GRB
    M=gp.Model('truck_robot')
    M.Params.Threads=1;M.Params.MIPGap=0.0001;M.Params.LazyConstraints=1
    M.Params.Seed=177;M.Params.OutputFlag=1;M.Params.DisplayInterval=30
    M.Params.IntFeasTol=1.e-7;M.Params.FeasibilityTol=1.e-8
    n=P.n;e=n+1;K=range(1,e);I=range(e);J=range(1,e+1)
    A=[(i,j)for i in I for j in J if i!=j and (i,j)!=(0,e)]
    truck=M.addVars(A,vtype=G.BINARY,name='x')
    use=M.addVars(K,vtype=G.BINARY,name='robot')
    L=M.addVars([(i,r)for i in I for r in K if i!=r],vtype=G.BINARY,name='launch')
    R=M.addVars([(r,j)for j in J for r in K if j!=r],vtype=G.BINARY,name='return')
    F=M.addVars([(i,j,r)for i,j in A for r in K if i!=r and j!=r],ub=1,name='f')
    W=M.addVars(K,name='wait')
    M.addConstr(truck.sum(0,'*')==1);M.addConstr(truck.sum('*',e)==1)
    for i in K:
        M.addConstr(truck.sum(i,'*')+use[i]==1);M.addConstr(truck.sum('*',i)+use[i]==1)
    for i,j in A:
        M.addConstr(F.sum(i,j,'*')<=truck[i,j])
    for r in K:
        M.addConstr(L.sum('*',r)==use[r])
        M.addConstr(R.sum(r,'*')==use[r])
        M.addConstr(F.sum(0,'*',r)==L[0,r])
        M.addConstr(F.sum('*',e,r)==R[r,e])
        for i in K:
            if i==r:continue
            incoming=F.sum('*',i,r);outgoing=F.sum(i,'*',r)
            M.addConstr(incoming+L[i,r]==outgoing+R[r,i])
            M.addConstr(incoming+L[i,r]<=use[r])
            M.addConstr(outgoing>=L[i,r])
            M.addConstr(L[i,r]+R[r,i]<=1)
        flight=gp.quicksum((P.r[i][r]+P.overhead)*L[i,r]for i in I if i!=r)+gp.quicksum(P.r[r][j]*R[r,j]for j in J if j!=r)
        overlap=gp.quicksum(P.td[i][j]*F[i,j,r]for i,j in A if r!=i and r!=j)
        M.addConstr(W[r]>=flight-overlap)
    M.setObjective(gp.quicksum(P.td[i][j]*truck[i,j]for i,j in A)+W.sum(),G.MINIMIZE)

    def cut(model,where):
        if where!=G.Callback.MIPSOL:return
        x=model.cbGetSolution(truck)
        path={i:j for (i,j) in A if x[i,j]>.5}
        k=0
        while k in path:k=path.pop(k)
        while path:
            k=next(iter(path));U=set()
            while k in path:
                U.add(k);k=path.pop(k)
            if U:model.cbLazy(gp.quicksum(truck[i,j]for i in U for j in U if i!=j)<=len(U)-1)
    M.Params.TimeLimit=max(0.,deadline-time.monotonic()-6)
    M.optimize(cut)
    result={'method':'Truck path MILP with capacity-one interval flows, exact rendezvous wait, integer subtour separation; metric shortcuts permit one service per customer.',
            'status':int(M.Status),'node_count':int(M.NodeCount)}
    if M.ObjBound>0 and math.isfinite(M.ObjBound):
        result['lower_bound']=M.ObjBound-1.e-5
    if M.SolCount:
        nxt={i:j for (i,j) in A if truck[i,j].X>.5}
        launch={i:r for i,r in L if L[i,r].X>.5}
        end={r:j for r,j in R if R[r,j].X>.5}
        route=[];s=0
        while s!=e:
            t=nxt.pop(s);H=[];r=launch.get(s,0)
            if r:
                while t!=end[r]:
                    H.append(t);t=nxt.pop(t)
            route.append((s,H,r,t));s=t
        assert not nxt
        ub=P.validate(route);assert ub<=M.ObjVal+1.e-4
        result['upper_bound']=ub
        if M.Status==G.OPTIMAL and abs(ub-M.ObjBound)<1.e-6:
            result.update(lower_bound=ub,exact_equality=True)
    return result

def main():
    name,src,dest,budget=sys.argv[1:]
    assert name.startswith('P0177-')
    data=json.loads(Path(src).read_bytes())
    P=Problem(data);deadline=time.monotonic()+float(budget)-2
    res=subset(P,deadline)if P.n<=12 else paths(P,deadline)
    Path(dest).write_text(json.dumps(res,allow_nan=False))
if __name__=='__main__':main()


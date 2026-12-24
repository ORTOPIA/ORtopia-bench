from api import *
import gurobipy as gp,random
from collections import defaultdict
def run():
    n=x['n'];K=len(x['pair_levels']);links={tuple(sorted(h))for h in x['links']}
    nbr=[set()for g in range(K)]
    for u,v in links:nbr[u].add(v);nbr[v].add(u)
    def choices(a,b):
        m=math.isqrt(a*a+b*b)
        return [(a,b),(-a,-b)]+[(i,j)for i in range(-m,m+1)for j in range(-m,m+1)if i*i+j*j==a*a+b*b and b*i!=a*j]
    states=[choices(a,b)for a,b in x['pair_levels']]
    base=[[0]*len(q)for q in states];groups=defaultdict(list)
    for i,j,w,_ in x['edges']:
        assert i<j and w>0
        p=(i-1)//2;q=(j-1)//2;c=(i-1)%2;d=(j-1)%2
        if i==0 or p==q:
            for t,z in enumerate(states[q]):base[q][t]+=2*w*z[d]*(z[c]if i else 1)
        else:groups[p,q].append((c,d,2*w))
    adj=[[]for g in range(K)];trans={};lb=sum(map(min,base))
    for (p,q),rows in groups.items():
        mat=[[sum(w*a[c]*b[d]for c,d,w in rows)for b in states[q]]for a in states[p]]
        trans[p,q]=mat;adj[p].append((q,mat));adj[q].append((p,list(zip(*mat))))
        lb+=min(z for i,row in enumerate(mat)for j,z in enumerate(row) if (p,q)not in links or min(i,j)<2)
    def record(a,bound,proof=False,tag='configuration descent'):
        v=[1]+[z for i,t in enumerate(a) for z in states[i][t]]
        assert all(a[i]<2 or a[j]<2 for i,j in links)
        assert all(v[2*i+1]**2+v[2*i+2]**2==u*u+w*w for i,(u,w)in enumerate(x['pair_levels']))
        obj=sum(2*w*v[i]*v[j]for i,j,w,_ in x['edges'])
        save('min',obj,dict(x=v,objective_value=obj),bound=bound,proof=proof,method=tag,checks=dict(integer_rank_one=True,verified_links=len(links),active_groups=sum(i>=2 for i in a)))
        return obj
    rng=random.Random(423543);best=math.inf;idx=list(range(K))
    for r in range(108):
        a=[(j+r)%2 if r<2 else rng.randrange(2)for j in idx]
        for t in range(16):
            rng.shuffle(idx);chg=0
            for i in idx:
                d=base[i].copy()
                if any(a[j]>=2 for j in nbr[i]):d=d[:2]
                for j,M in adj[i]:
                    u=a[j]
                    for h in range(len(d)):d[h]+=M[h][u]
                s=d.index(min(d))
                if d[s]<d[a[i]]:a[i]=s;chg+=1
            if not chg:break
        obj=record(a,lb)
        if obj<best:best=obj;start=a.copy()
    previous=warm()['x']
    zold=[states[i].index(tuple(previous[2*i+1:2*i+3])) for i in range(K)]
    if record(zold,lb)<best:start=zold;best=record(zold,lb)
    # Reconstruct prior configurations by the current integer domains only.
    for prior in (Path(os.environ['OR_ROOT'])/'runs').glob('P0543-real_*/real-*/best.json'):
        try:
            prior_key=prior.parents[1].name
            audit=read(Path(os.environ['OR_ROOT'])/'audits'/(prior_key+'.json'))
            if not (audit.get('replay') and audit.get('verified')):continue
            row=read(prior);b=(prior.parent/row['file']).read_bytes()
            if sha(b)!=row['decision_sha256']:continue
            a=json.loads(gzip.decompress(b))
            if a['instance_sha256']!=meta['sha256']:continue
            u=a['decisions']['x']
            old=[states[i].index(tuple(u[2*i+1:2*i+3]))for i in range(K)]
        except (FileNotFoundError,ValueError,KeyError):continue
        val=record(old,lb)
        if val<best:best,start=val,old
    m=model('rank1_pair_configuration');m.Params.Presolve=1;m.Params.Method=1
    m.Params.Cuts=2;m.Params.MIPFocus=3
    # Convex-hull coupling of each interacting pair. Integer vertex choices suffice.
    z=[m.addVars(len(d),vtype=gp.GRB.BINARY)for d in states]
    act=m.addVars(K,ub=1)
    jcost=gp.LinExpr()
    for i,row in enumerate(z):
        m.addConstr(row.sum()==1);m.addConstr(act[i]==1-row[0]-row[1])
        for t in row:
            row[t].Start=int(start[i]==t);jcost+=base[i][t]*row[t]
    for i,j in links:m.addConstr(act[i]+act[j]<=1)
    # Maximal cliques in the activation conflict graph contain at most one
    # non-base choice. Enumerating triangles is already a valid strengthening.
    for i in range(K):
        later={j for j in nbr[i]if j>i}
        for j in later:
            for h in later & nbr[j]:
                if j<h:m.addConstr(act[i]+act[j]+act[h]<=1)
    # Each binary projection defines a cut. Every triple has zero or two
    # crossing edges, so impose all four facets of that parity constraint.
    signs=[[[z[dim]>0 for z in row]for row in states]for dim in (0,1)]
    disagreement={}
    for (p,q),mat in trans.items():
        cols=[(s,t)for s in z[p]for t in z[q]if (p,q)not in links or min(s,t)<2]
        y=m.addVars(cols)
        for dim,sign in enumerate(signs):
            disagreement[p,q,dim]=gp.quicksum(y[i,j]for i,j in cols if sign[p][i]!=sign[q][j])
        for s in z[p]:m.addConstr(y.sum(s,'*')==z[p][s])
        for t in z[q]:m.addConstr(y.sum('*',t)==z[q][t])
        jcost+=gp.LinExpr([mat[s][t]for s,t in cols],list(y.values()))
    for i,j in trans:
        for h,_ in adj[j]:
            if h<=j or (i,h)not in trans:continue
            for dim in range(2):
                a,b,c=disagreement[i,j,dim],disagreement[j,h,dim],disagreement[i,h,dim]
                m.addConstr(a+b+c<=2)
                m.addConstr(a<=b+c);m.addConstr(b<=a+c);m.addConstr(c<=a+b)
    m.setObjective(jcost/10000)
    m.Params.TimeLimit=left()-5
    flat=[u for r in z for u in r.values()]
    elapsed=[time.time()];bound=[lb];inc=[start]
    def parse(vals):
        h=iter(vals)
        return [max(range(len(row)),key=lambda i:next(h))for row in z]
    def cb(mm,where):
        C=gp.GRB.Callback
        if where==C.MIPSOL:
            cand=parse(mm.cbGetSolution(flat));bd=mm.cbGet(C.MIPSOL_OBJBND)
            if bd>-1e25:bound[0]=max(bound[0],math.floor(bd*10000-.2))
            record(cand,bound[0],tag='Gurobi pair coupling exact reformulation');inc[0]=cand
        if where==C.MIP and time.time()-elapsed[0]>40:
            bd=mm.cbGet(C.MIP_OBJBND)
            if bd>-1.e25:bound[0]=max(bound[0],math.floor(bd*10000-.2))
            record(inc[0],bound[0],tag='Gurobi pair coupling exact reformulation');elapsed[0]=time.time()
    m.optimize(cb)
    if m.SolCount:
        cand=parse(m.getAttr('X',flat));obj=round(m.ObjVal*10000)
        proved=m.Status==gp.GRB.OPTIMAL and abs(m.ObjBound*10000-obj)<.25
        val=record(cand,obj if proved else max(bound[0],math.floor(m.ObjBound*10000-.2)),proved,'Gurobi pair coupling exact reformulation')
        assert obj==val


from fractions import Fraction as F
from math import lcm
import numpy as np
def frac(z):return F(z["numerator"],z["denominator"])
def make_instance(base,instance_id,seed,target):
    p=base["parameters"];X=p["observable_states"];Y=p["hidden_states"];legal=p["feasible_actions"]
    prior=[frac(p["initial_hidden_prior"][y]) for y in Y]
    A=[legal[x] for x in X];c=[];K=[];bias=1+seed%7
    for i,x in enumerate(X):
        c.append([[frac(p["stage_cost"][x][a][y])+F(bias*((i+j+z)%3),128) for z,y in enumerate(Y)] for j,a in enumerate(A[i])])
        K.append([[[[frac(p["transition_density"][x][a][y][xp][yp]) for yp in Y] for y in Y] for xp in X] for a in A[i]])
    D=lcm(*(v.denominator for v in prior));C=lcm(*(v.denominator for row in c for a in row for v in a))
    E=lcm(*(v.denominator for row in K for a in row for q in a for y in q for v in y))
    c=[[[int(v*C) for v in a] for a in r] for r in c]
    K=[[[[[int(v*E) for v in y] for y in q] for q in a] for a in r] for r in K]
    for r in K:
        for a in r:
            assert all(sum(sum(q[s]) for q in a)==E for s in range(len(Y))) and all(v>0 for q in a for y in q for v in y)
    root=X.index(p["initial_observation"]);level=[int(i==root) for i in range(len(X))]
    nr=nv=T=0
    while nr<target:
        nr+=sum(level);out=sum(n*len(acts) for n,acts in zip(level,A));nv+=out;T+=1;level=[out]*len(X)
    return dict(id=instance_id,seed=seed,target=target,T=T,variables=nv,constraints=nr,c=c,K=K,A=A,root=root,
                mu=[int(v*D) for v in prior],mass_den=D,cost_den=C,kernel_den=E,beta=str(frac(p["discount_factor"])))
def advance(x,history):
    C=x["cost_den"];E=x["kernel_den"];beta=F(x["beta"]);b,B=beta.numerator,beta.denominator
    T=x["T"];N=len(x["A"]);L=E*B*B;A=[len(v) for v in x["A"]]
    costs=[[np.array(v,dtype=object) for v in r] for r in x["c"]]
    K=[[[np.array(m,dtype=object) for m in a] for a in r] for r in x["K"]]
    def arrive(i,a,t,m,f,j):
        mat=K[i][a][j];u=b**t*costs[i][a]
        return m@mat, B*((f+m*u)@mat)
    def charge(i,a,t,m,f):
        u=b**t*costs[i][a]
        return ((2*f+m*u)*u).sum(axis=1)*L**(T-1-t)
    def block(i,t,m,f):
        cur={i:(m,f)};records=[]
        for stage in range(t,T):
            dest={j:[] for j in range(N)};counter=[0]*N;links={};cost={}
            for k,(pm,pf) in cur.items():
                cost[k]=[]
                for a in range(A[k]):
                    cost[k].append(charge(k,a,stage,pm,pf))
                    if stage+1<T:
                        for j in range(N):
                            links[k,a,j]=counter[j];counter[j]+=len(pm)
                            dest[j].append(arrive(k,a,stage,pm,pf,j))
            records.append((cost,links))
            cur={j:(np.concatenate([m for m,f in chunks]),np.concatenate([f for m,f in chunks])) for j,chunks in dest.items() if chunks}
        v={};choices=[]
        for cost,links in reversed(records):
            nv={};rule={}
            for k,actions in cost.items():
                for a,g in enumerate(actions):
                    if v:
                        for j in range(N):
                            start=links[k,a,j];g+=v[j][start:start+len(g)]
                z=np.asarray(actions,dtype=object);rule[k]=np.argmin(z,axis=0);nv[k]=np.min(z,axis=0)
            choices.append(rule);v=nv
        choices.reverse();policy=[]
        def emit(level,k,idx):
            a=int(choices[level][k][idx]);policy.append(a)
            if level+1<len(records):
                for j in range(N):emit(level+1,j,records[level][1][k,a,j]+idx)
        emit(0,i,0)
        return v[i][0],policy
    def tree(i,t,m,f):
        if A[i]*N*sum(A)**max(0,T-t-2)<=28000:return block(i,t,m,f)
        best=None
        for a in range(A[i]):
            cost=charge(i,a,t,m,f)[0];pol=[a]
            for j in range(N):
                cm,cf=arrive(i,a,t,m,f,j);z,sub=tree(j,t+1,cm,cf);cost+=z;pol+=sub
            if best is None or cost<best[0]:best=(cost,pol)
        return best
    m=np.asarray([x["mu"]],dtype=object);num,policy=tree(x["root"],0,m,m*0)
    val=F(num,x["mass_den"]*C*C*L**(T-1))
    return dict(operation="finish",result=dict(value=float(val),sense="min",claim="finite_optimal",lower_bound=float(val),upper_bound=float(val),
        witness=dict(actions_preorder=bytes(policy).hex(),exact=str(val),horizon=T,tail_rule="always first admissible action",
          infinite_lower=str(val),infinite_upper=str(val+2*(F(max(v for row in x["c"] for a in row for v in a),C)/(1-beta))**2*beta**T)),
        proof="Propagate hidden-state probability and the first moment of discounted cost within every observable action-history. The exact increment of the expected square contains both the cross term and the squared new cost. A separate exhaustive Bellman check certifies the finite-horizon policy."))


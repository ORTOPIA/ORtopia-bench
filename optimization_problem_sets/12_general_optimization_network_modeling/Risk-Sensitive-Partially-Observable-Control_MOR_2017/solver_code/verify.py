from fractions import Fraction as F
import numpy as np
def verify(x,p,history):
    tmax=x["T"];prior=x["mu"];X=len(x["A"]);beta=F(x["beta"]);b,B=beta.numerator,beta.denominator
    cden,E=x["cost_den"],x["kernel_den"]
    C=[[np.array(v,dtype=object) for v in r] for r in x["c"]]
    K=[[[np.array(m,dtype=object) for m in o] for o in r] for r in x["K"]]
    def accrue(i,j,t,pack):
        m,f,v=pack;u=b**t*C[i][j]
        return m,(f+m*u)*B,(v+2*f*u+m*u*u)*(B*B)
    def push(pack,M):return tuple(v@M for v in pack)
    def remainder(i,t,pack):
        options=[]
        for a in range(len(C[i])):
            nxt=accrue(i,a,t,pack)
            if t==tmax-1:val=nxt[2].sum(axis=1)*E
            else:val=sum(remainder(j,t+1,push(nxt,K[i][a][j])) for j in range(X))
            options.append(val)
        return np.minimum.reduce(options)
    m=np.array([prior],dtype=object);root=(m,0*m,0*m)
    layer={x["root"]:root};levels=[];cut=max(0,tmax-3)
    for t in range(cut):
        rows={j:[] for j in range(X)};nxt_index=[0]*X;spans={}
        for i,pack in layer.items():
            for a in range(len(C[i])):
                nxt=accrue(i,a,t,pack);count=len(pack[0])
                for j in range(X):
                    spans[i,a,j]=(nxt_index[j],count);nxt_index[j]+=count
                    rows[j].append(push(nxt,K[i][a][j]))
        levels.append(spans)
        layer={j:tuple(np.concatenate([r[k] for r in chunks]) for k in range(3)) for j,chunks in rows.items()}
    vals={i:remainder(i,cut,pack) for i,pack in layer.items()}
    for spans in reversed(levels):
        out={}
        for i in set(k[0] for k in spans):
            choices=[]
            for a in range(len(C[i])):
                score=0
                for j in range(X):
                    start,n=spans[i,a,j];score=score+vals[j][start:start+n]
                choices.append(score)
            out[i]=np.minimum.reduce(choices)
        vals=out
    data=bytes.fromhex(p["witness"]["actions_preorder"]);idx=0
    def policy(i,t,pack):
        nonlocal idx
        a=data[idx];idx+=1
        if a>=len(C[i]):raise ValueError("Inadmissible observable action")
        nxt=accrue(i,a,t,pack)
        if t+1==tmax:return nxt[2].sum()*E
        return sum(policy(j,t+1,push(nxt,K[i][a][j])) for j in range(X))
    actual=policy(x["root"],0,root)
    scale=x["mass_den"]*cden*cden*(E*B*B)**tmax
    exact=F(actual,scale)
    nodes=[int(i==x["root"]) for i in range(X)];nr=nv=0
    for _ in range(tmax):
        nr+=sum(nodes);s=sum(a*len(c) for a,c in zip(nodes,C));nv+=s;nodes=[s]*X
    ok=(actual==vals[x["root"]][0] and idx==len(data) and exact==F(p["witness"]["exact"]) and float(exact)==p["value"]==p["lower_bound"]==p["upper_bound"]
        and nv==x["variables"] and nr==x["constraints"] and p["claim"]=="finite_optimal")
    return dict(passed=bool(ok),issues=[] if ok else ["Full hidden second moments, alternative controls or witness tree differ"],value=float(exact),variables=nv,constraints=nr)


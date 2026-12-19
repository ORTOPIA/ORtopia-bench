from fractions import Fraction as F
def frac(q):return F(q["numerator"],q["denominator"])
def make_instance(base,instance_id,seed,target):
    model=base["parameters"]["D"];t=model["T"]
    while 2*((1<<t)-1)<target:t+=1
    p=[];r=[];o=[]
    for a in range(2):
        for b in range(2):
            kernel=model["P"][0][a][b];obs=model["O"][0][a][b]
            assert all(model["P"][i][a][b]==kernel and model["O"][i][a][b]==obs for i in range(5))
            p.append([int(frac(z)*64) for z in kernel])
            r.append([[int(frac(y)*256) for y in model["R"][i][a][b]] for i in range(5)])
            o.append([[int(frac(obs[i][j][k])*32) for j in range(2) for k in range(2)] for i in range(5)])
    n=2*((1<<t)-1)
    return dict(id=instance_id,seed=seed,target=target,T=t,variables=2*n,constraints=n,start=int(base["parameters"]["s_0"][1:]),
                phase=seed%5,transition64=p,reward256=r,observation32=o,
                timing="Hidden state is (business period mod T, condition); all conditions use the original joint-action kernel. Periodic service reward multiplier is (8+(period+phase)%5)/8. Each agent sees only its own observation history.")
def tables(x):
    p,r,o=x["transition64"],x["reward256"],x["observation32"]
    joint=[[sum(p[a][d]*o[a][d][z] for d in range(5)) for z in range(4)] for a in range(4)]
    beliefs=[[F(int(i==x["start"])) for i in range(5)]]+[[F(p[a][d]*o[a][d][z],joint[a][z]) for d in range(5)] for a in range(4) for z in range(4)]
    one=[[sum(b[i]*p[a][j]*r[a][i][j] for i in range(5) for j in range(5))/16384 for a in range(4)] for b in beliefs]
    return joint,one
def advance(x,history):
    j,one=tables(x);central=[F(0)]*17;local=[F(0)]*17
    for t in reversed(range(x["T"])):
        mult=F(8+(t+x["phase"])%5,8)
        def values(future):
            tail=[sum(F(j[a][z],2048)*future[1+4*a+z] for z in range(4)) for a in range(4)]
            return [[mult*v+tail[a] for a,v in enumerate(row)] for row in one]
        u=values(central);v=values(local)
        central=[max(row) for row in u]
        action0=max(range(4),key=v[0].__getitem__)
        local=[v[0][action0]]+[v[k][(k-1)%4] for k in range(1,17)]
    val,ub=local[0],central[0]
    return dict(operation="finish",result=dict(value=float(val),lower_bound=float(val),upper_bound=float(ub),sense="max",
        claim="original_optimal" if val==ub else "feasible",
        witness=dict(first_joint_action=action0,later="each agent takes its own most recent private bit",expected_exact=str(val),pooled_information_upper_exact=str(ub)),
        proof="Evaluate the two local policies exactly. If their return equals the optimum of the controller pooling both observations, the local policies are globally optimal. Conditional reset makes the pooled posterior depend only on the preceding joint action and observation."))


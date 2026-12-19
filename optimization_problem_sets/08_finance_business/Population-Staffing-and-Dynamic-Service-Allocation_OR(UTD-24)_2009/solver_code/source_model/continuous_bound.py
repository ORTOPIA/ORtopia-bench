"""Global lower bounds on the continuous-time stochastic population objective, equations (1)-(7)."""
from fractions import Fraction
from hashlib import sha256
import json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def rational(value):
    # Model parameters and input intensities are the decimal numbers written in JSON.
    return Fraction(str(value))


def grid_and_rates(p, steps):
    T = rational(p["T"])
    atoms = p["arrival_law"]["atoms"]
    mass = [rational(a["weight"]) for a in atoms]
    total = sum(mass)
    assert total > 0 and all(v > 0 for v in mass)
    grid = sorted({T * j / steps for j in range(steps + 1)} |
                  {rational(t) for a in atoms for t in a["knots"]})
    rates = []
    for a in atoms:
        knots = list(map(rational, a["knots"]))
        values = [list(map(rational, v)) for v in a["rates"]]
        assert knots[0] == grid[0] == 0 and knots[-1] == grid[-1] == T
        i = 0
        row = []
        for t in grid:
            while i + 2 < len(knots) and t > knots[i + 1]:
                i += 1
            weight = (t - knots[i]) / (knots[i + 1] - knots[i])
            row.append([x + weight*(y-x) for x,y in zip(values[i],values[i+1])])
        rates.append(row)
    return grid, [v/total for v in mass], rates


def exact_margins(p, steps, prices):
    grid, weights, rates = grid_and_rates(p,steps)
    mu = list(map(rational,p["mu"]))
    gamma = list(map(rational,p["gamma"]))
    penalty = list(map(rational,p["p"]))
    cost = list(map(rational,p["c"]))
    cls = [v-1 for v in p["activity_class"]]
    pool = [v-1 for v in p["activity_pool"]]
    objective = Fraction(0)
    pool_use = [Fraction(0)]*len(cost)
    scale = Fraction(1)
    assert len(prices) == len(weights)
    for w,rate,table in zip(weights,rates,prices):
        assert len(table)==len(grid) and all(len(row)==len(gamma) and min(row)>=0 for row in table)
        assert all(v==0 for v in table[-1])
        for t,(l,r) in enumerate(zip(table,table[1:])):
            dt=grid[t+1]-grid[t]
            derivative=[(b-a)/dt for a,b in zip(l,r)]
            objective += w*dt*sum(x*(2*a+b)+y*(a+2*b)
                                 for x,y,a,b in zip(l,r,rate[t],rate[t+1]))/6
            for values in (l,r):
                for i,g in enumerate(gamma):
                    price = g*values[i]-derivative[i]
                    if price>0:
                        scale=min(scale,penalty[i]*g/price)
                best=[Fraction(0)]*len(cost)
                for j,(i,k) in enumerate(zip(cls,pool)):
                    best[k]=max(best[k],mu[j]*values[i]-derivative[i])
                for k,val in enumerate(best):
                    pool_use[k]+=w*dt*val/2
    for c,use in zip(cost,pool_use):
        if use>0:
            scale=min(scale,c/use)
    return scale, objective


def verify(instance, certificate):
    assert certificate["instance_digest"] == digest(instance)
    s = rational(certificate["scale"])
    D = certificate["price_denominator"]
    assert type(D) is int and D>0 and 0<=s<=1
    table=[[[Fraction(v,D)*s for v in row] for row in layer] for layer in certificate["price_ticks"]]
    feasible, obj=exact_margins(instance["parameters"], certificate["price_intervals"],table)
    if feasible!=1 or str(obj)!=certificate["global_lower_exact"]:
        raise ValueError("Continuous dual inequalities or integrated lower bound failed")
    return obj


def digest(instance):
    return sha256(json.dumps(instance,sort_keys=True,ensure_ascii=False,allow_nan=False,separators=(",",":")).encode()).hexdigest()


def bound(instance, steps=32):
    p=instance["parameters"]
    grid,weights,rates=grid_and_rates(p,steps)
    nm=len(p["p"]);nr=len(p["c"]);N=len(grid)-1;A=len(weights)
    idx=np.arange(A*(N+1)*nm).reshape(A,N+1,nm)
    offset=idx.size
    aux=offset+np.arange(A*N*2*nr).reshape(A,N,2,nr)
    columns=offset+aux.size
    rows=[];cols=[];vs=[];rhs=[];c=np.zeros(columns)
    def row(indices,values,right):
        rows.extend([len(rhs)]*len(indices));cols.extend(indices);vs.extend(values);rhs.append(right)
    for a,w in enumerate(weights):
        for t in range(N):
            dt=float(grid[t+1]-grid[t])
            l,r=idx[a,t],idx[a,t+1]
            e0,e1=np.array(rates[a][t],float),np.array(rates[a][t+1],float)
            c[l]-=float(w)*dt*(2*e0+e1)/6;c[r]-=float(w)*dt*(e0+2*e1)/6
            for side,ids in enumerate((l,r)):
                for i,g in enumerate(p["gamma"]):
                    row([l[i],r[i],ids[i]],[1/dt,-1/dt,g],p["p"][i]*g)
                for j,(ic,kp) in enumerate(zip(p["activity_class"],p["activity_pool"])):
                    i,k=ic-1,kp-1
                    row([l[i],r[i],ids[i],aux[a,t,side,k]],[1/dt,-1/dt,p["mu"][j],-1],0.)
    for k,cost in enumerate(p["c"]):
        vc=[];vv=[]
        for a,w in enumerate(weights):
            for t in range(N):
                vc.extend(aux[a,t,:,k]);vv.extend([float(w*(grid[t+1]-grid[t])/2)]*2)
        row(vc,vv,cost)
    bounds=np.zeros((columns,2));bounds[:,1]=np.inf;bounds[idx[:,-1,:].ravel(),1]=0
    matrix=coo_matrix((vs,(rows,cols)),shape=(len(rhs),columns)).tocsr()
    sol=linprog(c,A_ub=matrix,b_ub=rhs,bounds=bounds,method="highs")
    if not sol.success:
        raise ValueError(sol.message)
    D=1<<26
    ticks=np.maximum(0,np.rint(sol.x[idx]*D)).astype(np.int64).tolist()
    table=[[[Fraction(v,D) for v in row] for row in part] for part in ticks]
    scale,obj=exact_margins(p,steps,table)
    cert=dict(scope="original_population_global_lower_bound",price_intervals=steps,price_denominator=D,
              price_ticks=ticks,scale=str(scale),global_lower_exact=str(scale*obj),instance_digest=digest(instance))
    verify(instance,cert)
    return cert


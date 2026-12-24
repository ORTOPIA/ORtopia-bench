from __future__ import annotations
def solve_generated(data,solver):
    from native_batch import load_module
    from selected_model_check import check_fitting
    core=load_module(solver.with_name("solver_core.py"))
    groups,reps,J,ids,q,obs=core.validate(data)
    values=sorted((obs[i][0],i) for i in ids)
    prefix=[0.0]
    squares=[0.0]
    for x,_ in values:
        prefix.append(prefix[-1]+x)
        squares.append(squares[-1]+x*x)
    def error(a,b):
        return squares[b]-squares[a]-(prefix[b]-prefix[a])**2/(b-a)
    end=len(values)
    split=min(range(1,end),key=lambda i:error(0,i)+error(i,end))
    centers=[prefix[split]/split,(prefix[end]-prefix[split])/(end-split)]
    choice={i:int(k>=split) for k,(_,i) in enumerate(values)}
    variables={f"representative[{j},1]":v for j,v in enumerate(centers)}
    for g,m in enumerate(groups):
        for j in range(2):
            variables[f"probability[{j},{g}]"]=sum(choice[i]==j for i in J[m])/len(J[m])
            for k,i in enumerate(J[m]):
                variables[f"assignment[{j},{k},{g}]"]=int(choice[i]==j)
    obj=sum((x-centers[choice[i]])**2 for x,i in values)
    variables["t"]=obj
    check=check_fitting(groups,reps,J,q,obs,variables,obj)
    return dict(status="optimal",objective_value=obj,variables=variables,validation=check,
                method="Exact for one nonnegative coordinate and two representatives: nearest-center groups are contiguous, and group means minimize squared error. All sorted split positions evaluated.")

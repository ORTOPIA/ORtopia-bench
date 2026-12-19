
import copy
import time
from solver_support import cli, number, unique
from model_impl import solve as run_model

def _expanded_data(data):
    data=copy.deepcopy(data)
    goods=unique(data["K"],"K")
    arcs=[tuple(map(str,a)) for a in data["A"]]
    if any(len(a)!=2 or a[0]==a[1] for a in arcs) or len(arcs)!=len(set(arcs)):
        raise ValueError("A must contain unique directed non-self arcs")
    for field in ("c_ij","f_ij","u_ij"):
        for i,j in arcs: number(data[field][i][j],field,0)
    deadline=time.monotonic()+3600
    counts={}
    for k in goods:
        d=number(data["d_k"][k],"d_k",0,strict=True)
        candidates=data.get("P_k",{}).get(k,[])
        endpoints=[]
        for path in candidates:
            path=[tuple(map(str,a)) for a in path]
            if not path or any(a not in arcs for a in path) or any(a[1]!=b[0] for a,b in zip(path,path[1:])):
                raise ValueError("P_k contains an invalid path")
            endpoints.append((path[0][0],path[-1][1]))
        if "s_k" in data and "t_k" in data:
            s,t=str(data["s_k"][k]),str(data["t_k"][k])
        elif endpoints and len(set(endpoints))==1:
            s,t=endpoints[0]
        else: raise ValueError("Need s_k/t_k or unambiguous path endpoints")
        if s==t: raise ValueError("Commodity origin and destination must differ")
        if any(e!=(s,t) for e in endpoints): raise ValueError("Conflicting commodity endpoints")
        adjacency={}
        for i,j in arcs:
            if data["u_ij"][i][j]>=d:
                adjacency.setdefault(i,[]).append(j)
        paths=[]
        def visit(i,nodes,path):
            if time.monotonic()>deadline:
                raise ValueError("Complete path generation timed out; no restricted-path optimum is reported")
            if i==t: paths.append(path); return
            for j in adjacency.get(i,[]):
                if j not in nodes: visit(j,nodes|{j},path+[[i,j]])
        visit(s,{s},[])
        data.setdefault("P_k",{})[k]=paths
        counts[k]=len(paths)
    return data,counts

def _check_expanded(data, result, tolerance=1e-5):
    try:
        goods=list(map(str,data['K']));arcs=[tuple(map(str,a)) for a in data['A']]
        xv=result['x_p_k'];yv=result['y_ij'];violations=[]
        def binary(x,label):
            value=number(x,label)
            violations.extend([max(0,-value,value-1),abs(value-round(value))])
            return value
        x={(k,i):binary(xv[f'{k},{i}'],'x') for k in goods for i in range(len(data['P_k'][k]))}
        y={(i,j):binary(yv[f'{i},{j}'],'y') for i,j in arcs}
        for k in goods:violations.append(abs(sum(x[k,i] for i in range(len(data['P_k'][k])))-1))
        for i,j in arcs:
            use={k:sum(x[k,p] for p,path in enumerate(data['P_k'][k]) if [i,j] in path) for k in goods}
            violations.append(max(0,sum(data['d_k'][k]*use[k] for k in goods)-data['u_ij'][i][j]*y[i,j]))
            violations.extend(max(0,use[k]-y[i,j]) for k in goods)
        objective=sum(data['d_k'][k]*sum(data['c_ij'][a][b] for a,b in path)*x[k,p]
                      for k in goods for p,path in enumerate(data['P_k'][k]))
        objective+=sum(data['f_ij'][i][j]*y[i,j] for i,j in arcs)
        error=abs(objective-number(result['objective_value'],'objective'))
        maximum=max(violations,default=0.0)
        return {'passed':maximum<=tolerance and error<=tolerance,'complete_for_tex_model':True,
                'groups':['7','8','9','10','D'],'max_violation':maximum,'objective_error':error,
                'checked_path_variables':len(x),'checked_arc_variables':len(y),'tolerance':tolerance}
    except (KeyError,TypeError,ValueError,OverflowError) as exc:
        return {'passed':False,'complete_for_tex_model':False,'reason':str(exc)}

def check_solution(data,result):
    expanded,_=_expanded_data(data)
    return _check_expanded(expanded,result)

def solve(data):
    if data.get("path_encoding") == "shared_two_arc_hubs":
        from hub_network import solve_hub
        return solve_hub(data)
    expanded,counts=_expanded_data(data)
    result=run_model(expanded)
    result['complete_path_counts']=counts
    result['path_scope']='all simple capacity-feasible paths; all other path variables fixed to zero'
    if result.get('objective_value') is not None:
        result['validation']=_check_expanded(expanded,result)
        if not result['validation']['passed']:raise ValueError('Full path model feasibility check failed')
        result['selected_paths']={k:[path for i,path in enumerate(expanded['P_k'][k]) if result['x_p_k'][f'{k},{i}']>.5][0] for k in expanded['K']}
    return result

if __name__=='__main__':cli(solve)

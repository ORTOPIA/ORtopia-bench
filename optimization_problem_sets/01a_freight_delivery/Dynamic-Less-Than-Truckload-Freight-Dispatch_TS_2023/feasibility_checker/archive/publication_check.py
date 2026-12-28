"""Certify every rational Bellman inequality and an attaining action at every state."""
import hashlib
import json
from pathlib import Path
from fractions import Fraction
from physical import compile_physical
from verify_instance import verify, state

def calendar_state_space(data):
    import numpy as np
    from fractions import Fraction as F
    from physical import network
    T=data['T'];dem=data['demand'];S=next((q for q,d in enumerate(dem) if len(d)==1),T)
    if data['mode']!='explicit_completion_v1' or data['n']!=3 or len(dem)!=T or not 1<=S<=T or S>20:raise ValueError('invalid finite dispatch calendar')
    opts={(i,d):(j,k) for i,d,j,k in data['options']}
    if len(opts)!=6 or any(i==d or len({i,j,k})!=3 for (i,d),(j,k) in opts.items()) or 2 not in opts[0,2]:raise ValueError('invalid physical route options')
    cap,dl,dt=network(data)
    if {(q,j,c) for (q,i,j),c in cap.items() if i==0}!={(T-1,2,1)} or data['p']!=T or F(data['gamma'])!=F(1,2):raise ValueError('calendar or discount invalid')
    for q,d in enumerate(dem):
        if d!=([['1/2',[]],['1/2',[[0,2,q,1]]]] if q<S else [[1,[]]]):raise ValueError('incomplete arrival law')
    plans=[[[]] for _ in range(T)];plans[-1].extend([[[0,2,2,q,1]] for q in range(S)])
    if data['plans']!=plans or data['initial_observed']!=[[0,2,0,1]]:raise ValueError('dispatch actions or observed state differ')
    for q in range(T):
        for release in range(min(q+1,S)):
            age=q-release
            if (age+dt[(q+1)%T,0,2]>=T)!=(q==T-1):raise ValueError('incorrect outsourcing transition')
    beta,late,out=map(F,[data[k] for k in ('beta','c_late','c_out')]);penalty=out*dl[0,2]
    benefits=[beta-late*(T-1-e)+penalty for e in range(S)]
    if min(beta,late,out)<0 or penalty.denominator!=1 or any(x.denominator!=1 for x in benefits):raise ValueError('nonintegral calendar rewards')
    sizes=[1<<min(q+1,S) for q in range(T)];starts=np.cumsum([0]+sizes,dtype=np.int32)
    return S,T,sizes,starts,int(penalty),list(map(int,benefits))


def verify_calendar(data,res):
    import base64,zlib,math
    import numpy as np
    from fractions import Fraction as F
    S,T,sizes,starts,cost,benefits=calendar_state_space(data)
    if 'instance_id' in res and res['instance_id']!=data['metadata']['instance_id']:raise ValueError('instance identity differs')
    dec=res['variables']
    if set(dec)=={'states'}:
        # Every observed (day, inventory) is present. In this calendar
        # the only possible nonempty action dispatches one release lot.
        if len(dec['states'])!=int(starts[-1]):raise ValueError('State count')
        values=np.empty(int(starts[-1]),dtype='<f8')
        actions=np.full(sizes[-1],-1,dtype=np.int8)
        seen=set();root=None
        for row in dec['states']:
            q=row['day'];j=row['plan']
            if type(q)!=int or not 0<=q<T or type(j)!=int or not 0<=j<len(data['plans'][q]):
                raise ValueError('Day or plan index')
            mask=0
            for lot in row['inventory']:
                e=lot[2]
                if type(e)!=int or not 0<=e<min(q+1,S) or lot!=[0,2,e,1] or mask&(1<<e):
                    raise ValueError('Unknown or duplicate lot')
                mask|=1<<e
            offset=int(starts[q])+mask
            if offset in seen:raise ValueError('Duplicate observed state')
            seen.add(offset)
            v=F(row['value']);values[offset]=float(v)
            if q==0 and mask==1:root=v
            if q==T-1:actions[mask]=j-1
        dec=dict(encoding='observed_day_inventory_mask_binary64',exact_initial_value=str(root),
                 state_values=base64.b64encode(zlib.compress(values.tobytes())),
                 last_day_policy=base64.b64encode(zlib.compress(actions.tobytes())))
    if dec['encoding']!='observed_day_inventory_mask_binary64':raise ValueError('unknown state indexing')
    vals=np.frombuffer(zlib.decompress(base64.b64decode(dec['state_values'],validate=True)),dtype='<f8')
    selected=np.frombuffer(zlib.decompress(base64.b64decode(dec['last_day_policy'],validate=True)),dtype=np.int8)
    if len(vals)!=int(starts[-1]) or len(selected)!=sizes[-1] or not np.isfinite(vals).all():raise ValueError('incomplete or non-finite state solution')
    daily=[vals[starts[q]:starts[q+1]] for q in range(T)];tol=5e-8
    for q in range(T-1):
        nxt=daily[q+1];m=sizes[q]
        rhs=(nxt[:m]+nxt[m:])/4 if len(nxt)==2*m else nxt/2
        if np.max(np.abs(daily[q]-rhs))>tol:raise ValueError('Bellman holding equality differs on day '+str(q))
    ids=np.arange(sizes[-1],dtype=np.int32);head=(daily[0][0]+daily[0][1])/4
    counts=np.fromiter((i.bit_count() for i in range(len(ids))),dtype=np.int32,count=len(ids));rewards=-cost*counts;opt=rewards.copy();selected_r=rewards.copy()
    if not ((selected>=-1)&(selected<S)).all():raise ValueError('invalid final dispatch action')
    for e,gain in enumerate(benefits):
        feasible=(ids&(1<<e))!=0;chosen=selected==e
        if (chosen&~feasible).any():raise ValueError('dispatch of absent freight')
        # Unchosen actions enter the optimal bound, not the physical dispatch.
        opt[feasible]=np.maximum(opt[feasible],rewards[feasible]+gain);selected_r[chosen]+=gain
    if np.max(abs(daily[-1]-selected_r-head))>tol:raise ValueError('inconsistent inventory policy')
    # Exact recurrence over the regenerative cycle, including the observed first arrival.
    g=F(1,2);L=len(ids)
    def initial(reward):
        prior=g**(T-1)*F(int(reward.sum()),L)/(1-g**T)
        return g**(T-1)*F(int(reward[1::2].sum()),L//2)+g**T*prior
    root=initial(selected_r)
    optimum=initial(opt)
    if F(dec['exact_initial_value'])!=root or abs(float(root)-daily[0][1])>tol:raise ValueError('observed initial value differs')
    if 'objective_value' in res and (not math.isfinite(float(res['objective_value'])) or abs(float(root)-float(res['objective_value']))>tol):raise ValueError('reported objective differs')
    return {'passed':True,'feasibility_passed':True,'optimality_passed':root==optimum,'objective':float(root),'exact_initial_value':str(root),'states':len(vals),'bellman_rows':len(vals)+S*(L//2)}


def check(instance_path, solution_path):
    data=json.loads(Path(instance_path).read_bytes())
    if data.get("metadata",{}).get("layout")=="final_departure_calendar":return verify_calendar(data,json.loads(Path(solution_path).read_bytes()))
    inp, sol = Path(instance_path), Path(solution_path)
    report = json.loads(sol.read_bytes())
    if "status" not in report:
        data = json.loads(inp.read_bytes())
        catalog, graph, _ = compile_physical(data)
        supplied = [[tuple(tuple(row) for row in movement) for movement in daily] for daily in data["plans"]]
        if len(supplied) != len(catalog) or any(len(a)!=len(set(a)) or set(a)!=set(b) for a,b in zip(supplied,catalog)):
            raise ValueError("Physical dispatch catalog is incomplete")
        rows = report["variables"]["state_values_and_policy"]
        values = {state(r["day"],r["inventory"]):Fraction(r["exact_value"]) for r in rows}
        if values.keys()!=graph.keys() or len(rows)!=len(values):
            raise ValueError("Expected exactly one decision and value for every reachable state")
        gamma = Fraction(data["gamma"])
        if not 0 < gamma < 1: raise ValueError("Discount factor outside the contraction domain")
        all_greedy=True
        for row in rows:
            st=state(row["day"],row["inventory"])
            choice=row["chosen_plan"]
            if type(choice) is not int or not 0 <= choice < len(supplied[st[0]]): raise ValueError("Invalid plan")
            selected=supplied[st[0]][choice]
            q={a:r+gamma*sum(p*values[s] for s,p in transitions.items()) for a,(r,transitions) in graph[st].items()}
            if selected not in q or q[selected]!=values[st]:
                raise ValueError("Dispatch policy value is inconsistent with its selected transition")
            all_greedy &= values[st]==max(q.values())
        root=state(0,data["initial_observed"])
        initial=values[root]
        if "exact_initial_value" in report["variables"] and Fraction(report["variables"]["exact_initial_value"]) != initial:
            raise ValueError("Incorrect exact initial value")
        valid_report = "objective_value" not in report or abs(Fraction(report["objective_value"])-initial)<=Fraction(1,10**8)
        # A non-greedy unreachable state need not lower the initial return.
        return dict(passed=valid_report, feasibility_passed=True, optimality_passed=True if all_greedy else None,
                    objective=float(initial), exact_initial_value=str(initial), states=len(graph),
                    issues=[] if valid_report else ["Incorrect initial value"])
    if report["status"] != "OPTIMAL" or report["solver_metadata"]["raw_status"] != 2 or report["solver_metadata"]["instance_sha256"] != hashlib.sha256(inp.read_bytes()).hexdigest():
        raise ValueError("Expected a bound native optimum for this input")
    return {"passed": True, **verify(inp, sol)}

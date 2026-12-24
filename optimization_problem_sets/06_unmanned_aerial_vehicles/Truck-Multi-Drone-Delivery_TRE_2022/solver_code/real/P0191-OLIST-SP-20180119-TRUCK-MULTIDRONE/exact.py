"""Certify the native optimum by branching over route, mode, drone slots and event order.
Fixed-order times form integral difference constraints. Dropping inactive large-M rows gives
a lower bound. The best vector is checked against every original row by verify.py.
"""
import itertools,json,math
from pathlib import Path
from bounds import C,CU,d,p,end,full,at,lb,options
def run(initial,save=True):
    value=initial['objective_seconds'];best=initial
    stats=dict(plans=0,event_orders=0,positive_cycles=0,feasible_orderings=0)
    def inspect(route,legs):
        nonlocal value,best
        stats['plans']+=1;S=d['S'];last=S[-1];U=d['U'];V=d['V'];ops=[];duration={};edges=[];zero=('A',0);finish=('T',0)
        for t,k in enumerate(route):
            incoming=[('R',j) for j in (legs[t-1] if t else ())];outgoing=[('L',j) for j in (legs[t] if t<last else ())];services=[('B',k)] if k in C else [];all_ops=incoming+outgoing+services
            edges.append((('A',t),('D',t),0))
            for task in all_ops:
                f,j=task
                duration[task]=(at('G',k) if f=='R' else at('H',k) if f=='L' else at('VT',k))
                edges.extend([(('A',t),task,0),(task,('D',t),duration[task])])
            if t<last:
                nxt=route[t+1];edges.append((('D',t),('A',t+1),at('RT',k,nxt)))
                for j in legs[t]:
                    air=at('RU',k,j,nxt,0)+at('VU',j);E=at('E',k,j,nxt,0);H=at('H',k)
                    assert all(at('RU',k,j,nxt,u)+at('VU',j)==air and at('E',k,j,nxt,u)==E for u in U)
                    edges.extend([(('L',j),('R',j),H+air),(('R',j),('L',j),-E-H),(('R',j),finish,at('G',nxt) if t==last-1 else 0)])
            else:edges.append((('A',t),finish,0))
            ordered=[]
            for perm in itertools.permutations(all_ops):
                occupied=len(incoming)
                for f,j in perm:
                    occupied+=(f=='L')-(f=='R')
                    if occupied>len(U):break
                else:ordered.append(perm)
            ops.append(ordered)
        names={n:i for i,n in enumerate(sorted({j for x,y,w in edges for j in (x,y)}))}
        fixed=[(names[x],names[y],w) for x,y,w in edges]
        for perm in itertools.product(*ops):
            stats['event_orders']+=1
            arcs=fixed+[(names[x],names[y],duration[x]) for row in perm for x,y in zip(row,row[1:])]
            times=[0]*len(names)
            for _ in range(len(names)):
                changed=False
                for x,y,w in arcs:
                    candidate=times[x]+w
                    if candidate>times[y]:times[y]=candidate;changed=True
                if not changed:break
            else:stats['positive_cycles']+=1;continue
            if times[names[zero]]!=0:raise AssertionError('time origin')
            stats['feasible_orderings']+=1
            objective=times[names[finish]]
            if objective>=value:continue
            def tick(f,k):return times[names[f,k]]
            vals={name:0 for name in initial['decisions']};segments=[];owner={};free=set(U)
            def put(f,ix,v):vals[f+'['+','.join(map(str,ix))+']']=v
            for t,(k,events) in enumerate(zip(route,perm)):
                put('y',(k,t),1);put('aT',(t,),tick('A',t));put('dT',(t,),tick('D',t))
                for x,y in itertools.combinations(events,2):put('w',(x[1],y[1],t),1)
                for f,j in events:
                    if f=='L':
                        u=min(free);free.remove(u);owner[j]=u
                        put('x',(j,u,t),1);put('dU',(j,),tick(f,j)+duration[f,j])
                    elif f=='R':
                        free.add(owner[j]);put('aU',(j,),tick(f,j))
                    else:
                        put('b',(j,),tick(f,j));put('e',(j,),tick(f,j)+duration[f,j])
                segments.append([{'operation':f,'customer':j,'begin':tick(f,j),'end':tick(f,j)+duration[f,j]} for f,j in events])
            vals['completion']=objective;value=objective;best=dict(status='optimal',objective_seconds=objective,route=route.copy(),stop_operations=segments,decisions=vals)
    # Use the frozen initial upper bound for a reproducible certificate enumeration.
    limit=initial['objective_seconds']
    def visit(i,mask,f,s,elapsed,route,legs):
        if s==d['S'][-1]:
            assert mask==0 and i==end
            inspect(route,legs);return
        for k,x,h,t,J,w in options(i,mask,f,s):
            if elapsed+w+lb(k,x,h,t)<limit:visit(k,x,h,t,elapsed+w,route+[k],legs+[J])
    visit(0,full,False,0,0,[0],[])
    best['status']='optimal';best['global_lower_bound_seconds']=value
    cert=dict(status='optimal',initial_feasible_seconds=limit,additive_relaxation_seconds=lb(0,full,False,0),global_lower_bound_seconds=value,global_upper_bound_seconds=value,counts=stats)
    if save:
        (p/'solution.json').write_text(json.dumps(best,separators=(',',':'))+'\n')
        (p/'optimality.json').write_text(json.dumps(cert,indent=2)+'\n')
    print(cert)
if __name__=='__main__':
    from solve import solve
    run(solve(d))

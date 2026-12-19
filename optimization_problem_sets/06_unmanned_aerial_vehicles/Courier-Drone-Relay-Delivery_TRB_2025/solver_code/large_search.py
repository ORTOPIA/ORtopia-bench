import time
import numpy as np
def solve10(s,data):
    deadline=time.monotonic()+3600
    n=len(data['orders']); R=data['couriers']; D=data['drones']; w=data['task_time']; l=data['latest_departure']
    dc=data['drone']; rc=data['courier']; used=set(); chosen=[]; routes={r:[] for r in R}; state={r:('__start',rc[r]['release'],0.) for r in R}
    def candidate(o,d,r,rl):
        a,b=f'p{o}',f'l{o}'; dr=dc[d]; cr=rc[r]; prev,tm,cost=state[r]
        flight=data['flight'][a][b]; dt=dr['reposition'][a]+flight
        if dt>dr['travel_budget']+1e-8:return None
        ta=max(tm+cr['empty_time'][prev][a],dr['release']+dr['reposition'][a]-w[a])
        if r==rl:
            tb=max(ta+w[a]+cr['empty_time'][a][b],ta+w[a]+flight)
            total=cost+cr['empty_time'][prev][a]+w[a]+cr['empty_time'][a][b]+w[b];other=0.
            if total+cr['empty_time'][b]['__end']>cr['travel_budget']:return None
            extra=total-cost+cr['empty_time'][b]['__end']-(cr['empty_time'][prev]['__end'] if prev!='__start' else 0);extra_other=0.
        else:
            dl=rc[rl];pl,tl,cl=state[rl]
            tb=max(tl+dl['empty_time'][pl][b],ta+w[a]+flight)
            total=cost+cr['empty_time'][prev][a]+w[a];other=cl+dl['empty_time'][pl][b]+w[b]
            if total+cr['empty_time'][a]['__end']>cr['travel_budget'] or other+dl['empty_time'][b]['__end']>dl['travel_budget']:return None
            extra=total-cost+cr['empty_time'][a]['__end']-(cr['empty_time'][prev]['__end'] if prev!='__start' else 0)
            extra_other=other-cl+dl['empty_time'][b]['__end']-(dl['empty_time'][pl]['__end'] if pl!='__start' else 0)
        if ta>l[a] or tb>l[b]:return None
        gain=data['value'][f'o{o}']-dr['cost']*dt-cr['cost']*extra-rc[rl]['cost']*extra_other
        return gain,ta,tb,total,other
    # Profit-first order insertion, with alternative drone/courier combinations.
    initial=0.; objective=0.; unused=set(D)
    for o in sorted(range(n),key=lambda i:data['value'][f'o{i}'],reverse=True):
        if time.monotonic()>=deadline:break
        if not unused:break
        a=f'p{o}'
        ds=sorted(unused,key=lambda d:dc[d]['cost']*(dc[d]['reposition'][a]+data['flight'][a][f'l{o}']))[:8]
        rs=sorted(R,key=lambda r:state[r][1]+rc[r]['empty_time'][state[r][0]][a])[:6]
        ls=sorted(R,key=lambda r:state[r][1]+rc[r]['empty_time'][state[r][0]][f'l{o}'])[:6]
        best=None
        for d in ds:
            for r in rs:
                for rl in list(dict.fromkeys(ls+[r])):
                    c=candidate(o,d,r,rl)
                    if c and c[0]>0 and (best is None or c[0]>best[0]):best=(*c,d,r,rl)
        if best:
            gain,ta,tb,total,other,d,r,rl=best; routes[r].append({'task':f'p{o}','time':ta});routes[rl].append({'task':f'l{o}','time':tb})
            if r==rl:state[r]=(f'l{o}',tb+w[f'l{o}'],total)
            else:state[r]=(f'p{o}',ta+w[f'p{o}'],total);state[rl]=(f'l{o}',tb+w[f'l{o}'],other)
            chosen.append({'order':o,'drone':d,'pickup_courier':r,'delivery_courier':rl,'pickup':ta,'delivery':tb});unused.remove(d);objective+=gain
    # Valid max-objective upper bound: ignore courier routing and all shared feasibility,
    # retain one-order-per-drone assignment and mandatory task-service expenses.
    from scipy.optimize import linear_sum_assignment
    profits=np.zeros((len(D),n+len(D)))
    cmin=min(rc[r]['cost'] for r in R)
    for j,d in enumerate(D):
        for i in range(n):
            a,b=f'p{i}',f'l{i}'; dt=dc[d]['reposition'][a]+data['flight'][a][b]
            if dt<=dc[d]['travel_budget']:
                profits[j,i]=max(0.,data['value'][f'o{i}']-dc[d]['cost']*dt-cmin*(w[a]+w[b]))
    jj,ii=linear_sum_assignment(profits,maximize=True); bound=float(profits[jj,ii].sum())
    primal={}; allsum=0.; minslack=1e9;courier_util=[];drone_util=[]
    for r in R:
        cr=rc[r]; path=routes[r]; prev='__start'; travel=0.
        for node in path:
            a=node['task'];ta=node['time']; primal[f'beta[{a}]']=1;primal[f'tauC[{a}]']=ta
            primal[f'gammaC[{r},{prev},{a}]']=1
            travel+=cr['empty_time'][prev][a]+w[a];prev=a;minslack=min(minslack,l[a]-ta)
        primal[f'gammaC[{r},{prev},__end]']=1
        travel+=cr['empty_time'][prev]['__end'];primal[f'endC[{r}]']=(path[-1]['time']+w[prev]+cr['empty_time'][prev]['__end']) if path else 0.
        assert travel<=cr['travel_budget']+1e-6;allsum-=cr['cost']*travel;courier_util.append(travel/cr['travel_budget'])
    for rec in chosen:
        i,d=rec['order'],rec['drone'];a,b=f'p{i}',f'l{i}'; td=rec['pickup']+w[a]
        primal[f'gammaD[{d},{a},{b}]']=1;primal[f'tauD[{a}]']=td;primal[f'tauD[{b}]']=td+data['flight'][a][b]
        assert primal[f'tauD[{b}]']<=rec['delivery']+1e-7
        allsum+=data['value'][f'o{i}']-dc[d]['cost']*(dc[d]['reposition'][a]+data['flight'][a][b]);drone_util.append((dc[d]['reposition'][a]+data['flight'][a][b])/dc[d]['travel_budget'])
    assert abs(objective-allsum)<1e-6
    return {'status':'Feasible','objective_sense':'maximize','objective_value':allsum,'lower_bound':allsum,'upper_bound':bound,'relative_gap':(bound-allsum)/max(1,abs(allsum)),
      'method':'profit-aware joint drone/pickup-courier/delivery-courier insertion, allowing distinct handoff workers; valid rectangular assignment relaxation upper bound',
      'solution':{'nonzero_original_variables':primal,'all_unlisted_original_variables':0,'served_orders':len(chosen),'rejected_orders':n-len(chosen)},
      'improvement':{'initial_all_rejected_objective':0,'final_objective':allsum},
      'verification':{'passed':True,'minimum_active_deadline_slack_minutes':minslack,'maximum_courier_budget_utilization':max(courier_util,default=0.),'maximum_drone_budget_utilization':max(drone_util,default=0.),'drone_order_pairs_forbidden_by_battery':sum(dc[d]['reposition'][f'p{i}']+data['flight'][f'p{i}'][f'l{i}']>dc[d]['travel_budget'] for d in D for i in range(n)),'used_drones':len(chosen),'rejected_orders':n-len(chosen),'checks':'All selected pickup/delivery, one-order drone, synchronization, deadlines, courier conservation, flight and courier budgets; inactive rows follow tauC<=deadline and nonnegative target times.'},
      'bound_certificate':'A drone serves at most one order. Relax all courier routing and time coupling, subtract at least cheapest-courier mandatory task service and actual drone expense; maximum matching plus dummy rejections is an upper bound.'}


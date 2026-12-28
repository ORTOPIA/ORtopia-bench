def timetable_upper(model):
    stations=model['stations']
    upper=max(base+limits[1]+(stations-1)*(dwell+model['running_time'])+dwell
              for base,limits,dwell in zip(model['baseline_arrivals'],model['shift_bounds'],model['dwells']))
    latest=max((p['arrival'] for scenario in model['scenarios'] for p in scenario['passengers']),default=1)
    return max(upper,latest+1+(stations-1)*model['running_time'])

def add_grid_decisions(model,timetable):
    import base64
    import numpy as np
    times=np.arange(1,timetable_upper(model)+1)
    for trip in timetable:
        arrivals=np.asarray(trip['arrival'])[:,None]
        for name,field in [('arrival_prefix_bits',times<arrivals),('arrival_event_bits',times==arrivals)]:
            trip[name]=base64.b64encode(np.packbits(field,axis=1,bitorder='little').tobytes()).decode('ascii')

def verify_grid_decisions(model,timetable,upper):
    """Verify both original indexed binary fields and the first-difference equality at every minute."""
    import base64
    import numpy as np
    stations=model['stations'];times=np.arange(1,upper+1);width=(upper+7)//8
    error=0
    for trip in timetable:
        arr=np.asarray(trip['arrival'])[:,None]
        expected=times<arr
        keys=('arrival_prefix_bits','arrival_event_bits')
        presence=tuple(key in trip for key in keys)
        if any(presence) and not all(presence):raise ValueError('Supply both packed arrival indicator families')
        if all(presence):
            fields=[]
            for name in keys:
                raw=base64.b64decode(trip[name],validate=True)
                if len(raw)!=stations*width:raise ValueError('Incorrect station/minute grid length')
                bits=np.unpackbits(np.frombuffer(raw,dtype=np.uint8).reshape(stations,width),axis=1,bitorder='little')
                if bits[:,upper:].any():raise ValueError('Nonzero padding in packed time grid')
                fields.append(bits[:,:upper])
            prefix,event=fields
        else:
            prefix,event=expected,times==arr
        previous=np.concatenate([np.ones((stations,1),dtype=np.int8),prefix[:,:-1].astype(np.int8)],axis=1)
        delta=previous-prefix
        error+=int(np.count_nonzero(prefix!=expected)+np.count_nonzero(event!=(times==arr))+np.count_nonzero(event!=delta))
    cells=len(timetable)*stations*upper
    return dict(passed=error==0,grid_cells=cells,indexed_binary_decisions=2*cells,
                original_first_difference_equalities=cells,unequal_entries=error,scope='arrival prefix e and arrival event g per train, station and minute')

"""Independent timetable, service-choice, load and finite inventory check for P0123."""
import math,collections
def check_solution(data,result):
    d=data['completed_model'];tt=result['timetable'];solutions=result['scenario_solutions'];S=d['stations'];tol=1e-6;errors=[];count=0
    def check(ok,label):
        nonlocal count
        count+=1
        if not ok:errors.append(label)
    def eq(a,b,label):check(math.isfinite(a) and math.isfinite(b) and abs(a-b)<=tol,label)
    def integer(v):return isinstance(v,(int,float)) and not isinstance(v,bool) and math.isfinite(v) and abs(v-round(v))<=tol
    named=bool(tt and 'train_id' in tt[0] and 'id' not in tt[0])
    if named:
        # The fixed-route-only encoding names trains by source IDs. Do not
        # infer any unreported transport choice or demand-responsive service.
        if any(set(t)&{'id','arrival','departure'} for t in tt):raise ValueError('Mixed timetable encodings')
        tt=[dict(t,id=t['train_id'],arrival=t['arrivals'],departure=t['departures']) for t in tt]
        indices={t['id']:i for i,t in enumerate(tt)}
        translated=[]
        for row in solutions:
            if (set(row)&{'scenario','drt'} or not ('direct_trips' in row or 'drt_trips' in row)
                    or row.get('direct_trips',[])!=[] or row.get('drt_trips',[])!=[]):
                raise ValueError('Require explicitly empty direct services')
            assignments=[]
            for x in row['assignments']:
                if x['mode'] not in ('fixed','train') or set(x)&{'passenger','service'}:
                    raise ValueError('Mixed service encodings')
                assignments.append(dict(x,mode='FLS',passenger=x['passenger_id'],service=indices[x['train_id']]))
            translated.append(dict(row,scenario=row['scenario_id'],drt=[],assignments=assignments))
        solutions=translated
    check(len(tt)==len(d['train_order_ids']) and [t['id'] for t in tt]==d['train_order_ids'],'complete ordered timetable')
    # TeX chooses a finite grid covering every permitted all-stop timetable and
    # every constructed DRT trip. This bound is derived from input parameters,
    # never from the incumbent or objective, and is reported in the certificate.
    upper=max(d['baseline_arrivals'][i]+d['shift_bounds'][i][1]+(S-1)*(d['dwells'][i]+d['running_time'])+d['dwells'][i] for i in range(len(tt)))
    latest_request=max((p['arrival'] for s in d['scenarios'] for p in s['passengers']),default=1)
    upper=max(upper,latest_request+1+(S-1)*d['running_time'])
    # The timetable encodes a stop by the train's prescribed dwell.
    # Only intermediate stations may be passed with zero dwell.
    stops = [[False] * S for _ in tt]
    for i,t in enumerate(tt):
        check(len(t['arrival'])==S and len(t['departure'])==S,'full station times')
        shift=t['arrival'][0]-d['baseline_arrivals'][i];check(d['shift_bounds'][i][0]-tol<=shift<=d['shift_bounds'][i][1]+tol,'first-station shift')
        for u in range(S):
            a,b=t['arrival'][u],t['departure'][u];check(integer(a) and integer(b) and 1<=a<=b<=upper,'integer grid and nonnegative dwell')
            dwell = b - a
            stops[i][u] = abs(dwell - d['dwells'][i]) <= tol
            check(stops[i][u] or (0 < u < S - 1 and abs(dwell) <= tol),
                  'prescribed dwell or skipped intermediate station')
            if named:
                if 'shift' in t:eq(t['shift'],shift,'reported departure shift')
                if 'dwells' in t:eq(t['dwells'][u],dwell,'reported dwell')
                if 'stops' in t:eq(t['stops'][u],int(stops[i][u]),'reported stop')
            if u:eq(a,t['departure'][u-1]+d['running_time'],'running dynamics')
            if i:check(b-tt[i-1]['departure'][u]>=d['headway']-tol,'headway')
    # e,z,g,h are uniquely reconstructed indicator arrays from these checked
    # integer timestamps: sum e=a-1, sum z=d-1, and first differences g/h.
    scenarios={s['id']:s for s in d['scenarios']};out={s['scenario']:s for s in solutions}
    check(len(scenarios)==len(d['scenarios']) and set(out)==set(scenarios) and len(out)==len(solutions),'all scenario decisions')
    check(all(math.isfinite(s['probability']) and s['probability']>=0 for s in scenarios.values()),'scenario probability domain');eq(sum(s['probability'] for s in scenarios.values()),1.,'scenario probability mass')
    expected=0.
    for sid,sc in scenarios.items():
        r=out[sid];drt=r['drt'];forms=r['formations'];groups={p['id']:p for p in sc['passengers']};assign={a['passenger']:a for a in r['assignments']}
        check(len(groups)==len(sc['passengers']) and len(assign)==len(r['assignments']) and set(assign)==set(groups),'every group assigned exactly once')
        forms=[([x]*S if integer(x) else x) for x in forms]
        if len(forms)!=len(tt) or not all(isinstance(row,list) and len(row)==S and all(integer(x) and 1<=x<=d['max_formation'] for x in row) for row in forms):
            return {'passed':False,'errors':['FLS station formation domain'],'checked':count}
        check(len({(q['origin'],q['destination'],q['departure']) for q in drt})==len(drt),'DRT eta binary: unique origin/destination/departure')
        for q in drt:
            check(isinstance(q['origin'],int) and isinstance(q['destination'],int) and 0<=q['origin']<q['destination']<S,'DRT node domain')
            check(integer(q['departure']) and q['departure']>=1 and q['departure']+q['duration']<=upper,'DRT finite time grid')
            eq(q['duration'],(q['destination']-q['origin'])*d['running_time'],'DRT correct forward duration')
            check(integer(q['formation']) and 1<=q['formation']<=d['max_formation'],'DRT formation one-hot domain')
        loads=[[0]*(S-1) for _ in tt];drloads=[0]*len(drt);pa=0.
        board=[[0]*S for _ in tt];alight=[[0]*S for _ in tt]
        for pid,p in groups.items():
            a=assign[pid];u,v,at,n=p['origin'],p['destination'],p['arrival'],p['size'];opts=[]
            for i,t in enumerate(tt):
                if stops[i][u] and stops[i][v] and t['departure'][u] >= at:
                    opts.append((t['departure'][u], 'FLS', i, t['arrival'][v] - t['departure'][u]))
            for i,q in enumerate(drt):
                if q['origin']==u and q['destination']==v and q['departure']>=at:opts.append((q['departure'],'DRT',i,q['duration']))
            check(bool(opts),'available service')
            if not opts:continue
            earliest=min(o[0] for o in opts);choices=[o for o in opts if o[0]==earliest];check(len(choices)==1,'strict unique earliest service')
            dep,mode,idx,ride=choices[0];check((a['mode'],a['service'])==(mode,idx),'earliest service assignment');eq(a['wait'],dep-at,'waiting equality');eq(a['ride'],ride,'ride equality')
            if mode=='FLS':
                if named and 'departure' in a:eq(a['departure'],dep,'reported departure')
                board[idx][u]+=n;alight[idx][v]+=n
                for u0 in range(u,v):loads[idx][u0]+=n
            else:drloads[idx]+=n
            pa+=d['value_time']*(d['wait_weight']*(dep-at)+d['ride_weight']*ride)*n
        events=collections.defaultdict(lambda:collections.Counter());op=0.
        for i,t in enumerate(tt):
            if named:
                if 'boarding' in r:check(r['boarding'][i]==board[i],'reported boarding')
                if 'alighting' in r:check(r['alighting'][i]==alight[i],'reported alighting')
                if 'loads' in r:check(r['loads'][i] in (loads[i],loads[i]+[0]),'FLS onboard conservation')
            else:check(r['loads'][i]==loads[i],'FLS onboard conservation')
            check(all(x<=d['capacity']*forms[i][u]+tol for u,x in enumerate(loads[i])),'FLS capacity')
            op+=sum((.55+.35*x)*d['running_time'] for x in forms[i][:-1])
            for u in range(1,S-1):events[u][t['arrival'][u]]+=forms[i][u-1];events[u][t['departure'][u]]-=forms[i][u]
        for i,q in enumerate(drt):
            eq(q['passengers'],drloads[i],'DRT passenger conservation');check(drloads[i]<=d['capacity']*q['formation']+tol,'DRT capacity');op+=(.55+.35*q['formation'])*q['duration'];events[q['origin']][q['departure']]-=q['formation'];events[q['destination']][q['departure']+q['duration']]+=q['formation']
        inv=None
        if not named or 'inventory' in r:
            inv={entry['station']:entry['events'] for entry in r['inventory']}
            check(set(inv)==set(range(1,S-1)),'all intermediate inventories')
        for u in range(1,S-1):
            cur=d['initial_units'][u];check(0<=cur<=d['depot_capacity'][u],'initial inventory bounds');rows=[]
            for t,change in sorted(events[u].items()):
                cur+=change;check(0<=cur<=d['depot_capacity'][u],'inventory balance/capacity at every net event');rows.append([t,cur])
            if inv is not None:check(inv[u]==rows,'reported inventory follows exact arrivals/departures')
        obj=d['zeta_pa']*pa+d['zeta_op']*op
        if named:
            if 'passenger_cost' in r:eq(r['passenger_cost'],d['zeta_pa']*pa,'passenger objective')
            if 'operator_cost' in r:eq(r['operator_cost'],op,'operator objective')
            if 'operating_cost' in r:eq(r['operating_cost'],d['zeta_op']*op,'operator objective')
            if 'objective' in r:eq(r['objective'],obj,'scenario objective')
        else:
            eq(r['passenger_cost'],pa,'passenger objective');eq(r['operator_cost'],op,'operator objective');eq(r['objective'],obj,'scenario objective')
        expected+=sc['probability']*obj
    eq(result['objective'],expected,'expected objective')
    grid=None
    if d.get('indexed_arrivals'):
        grid=verify_grid_decisions(d,tt,upper)
        check(grid['passed'],'arrival prefix and event decisions satisfy every minute-indexed equality')
    claims={'operator objective','passenger objective','scenario objective','expected objective'}
    physical=[x for x in errors if x not in claims]
    return {'passed':not errors,'feasibility_passed':True if not physical else None,
            'objective_verified':not bool(claims.intersection(errors)),'constraint_errors':physical[:20],'errors':errors[:50],'checked':count,'arrival_indicator_validation':grid,'derived_finite_grid_upper':upper,'objective_recomputed':expected,'scope':'all timetable/grid indicator completion, integer formation/binary service choice, unique earliest service, passenger/load conservation, every intermediate inventory event, full expected objective'}

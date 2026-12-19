"""Evaluate unrounded fine-grid dispatches against the time-expanded source."""
import math
import numpy as np


def check_fractional(raw,submission,ctx,helper):
    d=raw['completed_model_data'];key=next((k for k in ('decision_values','variables','variable_values') if k in submission),'decision_values')
    try:
        values=submission[key]
        if ctx and (not isinstance(values,dict) or ctx.get('name_map',{}).get('variables') or next(helper.clock_names(d)) not in values):
            from field_alignment import align_variable_values
            names=list(helper.clock_names(d));values=align_variable_values(ctx,names,values,key)
            if not isinstance(values,dict):values=dict(zip(names,values,strict=True))
        if not isinstance(values,dict):return None
        if not any(type(value) is float and not value.is_integer() for name,value in values.items() if name.startswith(('flight_','direct_'))):return None
        if len(values)!=helper.clock_counts(d)['variables']:raise ValueError('Wrong original dispatch variable count')
        base,H,turn,rt,buckets,tickets=helper.clock_data(d);fleet=d['vehicles'];nodes=d['nodes'];tick=d['tick_minutes'];N=len(fleet);V=len(nodes)
        parking=np.zeros((N,V,H+2));parking[:,:,0]=np.array([[j==base for j in nodes] for n in fleet]);corr={}
        x={};active={};weighted={};travel={};energy={};cost=0.;errors={}
        def check(tag,*residuals):
            errors[tag]=max(errors.get(tag,0.),*(float(np.max(z,initial=0)) for z in residuals))
        def get(k):
            value=values[k]
            if type(value) not in (int,float) or not math.isfinite(value):raise ValueError('Invalid source value '+k)
            return value
        for i,j,s,n,lo,hi in buckets:
            prefix=f'flight_{i}_{j}_{s}_{n}_';vec=np.fromiter((get(prefix+str(t)) for t in range(lo,hi+1)),dtype=float,count=hi-lo+1)
            check('binary_bounds_and_integrality',-vec,vec-1,abs(vec-np.rint(vec)))
            dur=rt[i,j];size=float(vec.sum());x[i,j,s,n]=size;sn=s,n
            active[sn]=active.get(sn,0.)+size;weighted[sn]=weighted.get(sn,0.)+np.dot(np.arange(lo+dur,hi+dur+1),vec)
            travel[sn]=travel.get(sn,0.)+dur*size;energy[sn]=energy.get(sn,0.)+d['energy'][f'{i}_{j}']*size;cost+=d['cost'][f'{i}_{j}']*size
            k=fleet.index(n);parking[k,nodes.index(i),lo+1:hi+2]-=vec;parking[k,nodes.index(j),lo+dur+1:hi+dur+2]+=vec
            row=corr.setdefault((i,j),np.zeros(H+2));row[lo+1:hi+2]+=vec;row[lo+dur+1:hi+dur+2]-=vec
        park=np.cumsum(parking[:,:,:H+1],axis=2);check('all_parking_bounds',-park,park-1)
        check('all_station_capacity',park.sum(axis=0)-np.array([d['pad_capacity'][str(j)] for j in nodes])[:,None])
        for row in corr.values():check('all_corridor_capacity',np.cumsum(row[:H+1])-d['corridor_capacity'])
        cap=d['battery_capacity'];minimum=d['minimum_battery'];L=max(4*H,4*cap+2*max(d['energy'].values()))
        family={f:{(s,n):get(f'{f}[{s},{n}]') for s in (range(1,3) if f=='charge' else range(3)) for n in fleet} for f in ('arrival','departure','battery','charge')};ar,de,bt,ch=(family[k] for k in ('arrival','departure','battery','charge'))
        for n in fleet:
            check('initial_values',abs(ar[0,n]),abs(de[0,n]),abs(bt[0,n]-cap))
            check('route_balance',abs(active[1,n]-1),active[2,n]-active[1,n],abs(sum(x.get((base,j,s,n),0)-x.get((j,base,s,n),0) for j in nodes if j!=base for s in (1,2))))
            for j in nodes:check('route_continuity',sum(x.get((j,i,2,n),0)-x.get((i,j,1,n),0) for i in nodes if i!=j))
            for s in (1,2):
                sn=s,n;ac=active[sn];t=ar[sn];p=de[sn];u=bt[sn];q=ch[sn];b=bt[s-1,n];previous=ar[s-1,n];at=weighted[sn];tr=travel[sn]
                check('bounds',-t,t-H,-p,p-H,minimum-u,u-cap,-q,q-cap,ac-1)
                check('all_original_clock_rows',at-t,t-at-H*(1-ac),previous+turn*ac+tr-t,t-previous-H*ac,abs(p-t+tr))
                check('all_original_battery_rows',abs(u-b-q+energy[sn]),b+q-cap,q-cap*ac)
                if s==1:check('first_charge',abs(q))
                else:check('charge_site_and_rate',q-cap*sum(x.get((i,j,s,n),0) for i in d['vertiports'] for j in nodes if j!=i),q-d['charge_per_minute']*tick*(p-previous))
        pax=d['passengers'];served=np.zeros(len(pax));loads={};groups={}
        for a,s,n in tickets:
            val=get(f'direct_{a}_{s}_{n}');p=pax[a];i,j=p['op_a'],p['dp_a'];req=p['dt_a']/tick;latest=min(p['latest_dep'],p['dt_a']+d['max_wait_minutes'])/tick
            check('binary_bounds_and_integrality',-val,val-1,abs(val-round(val)))
            check('all_passenger_links',val-x[i,j,s,n],ar[s-1,n]-req-L*(1-val),req-L*(1-val)-de[s,n],de[s,n]-latest-L*(1-val))
            served[a]+=val;loads[s,n]=loads.get((s,n),0.)+p['q_a']*val;groups[s,n]=groups.get((s,n),0.)+val
        check('unique_service',served-1)
        for sn in loads:check('seats_and_parties',loads[sn]-d['seat_capacity'],groups[sn]-2)
        obj=sum(((p['fs'] if p['so_a'] else p['fd'])+p['p_a'])*served[a]-p['p_a'] for a,p in enumerate(pax))-cost
        if 'objective_value' in submission:
            declared=submission['objective_value']
            if not math.isfinite(declared):raise ValueError('Nonfinite objective')
            check('objective',abs(obj-declared))
        if ctx and ctx.get('export_values'):ctx['exported_values']=values
        return dict(passed=max(errors.values())<=1e-5,objective_recomputed=float(obj),original_violations=errors)
    except (TypeError,ValueError,IndexError,KeyError,OverflowError) as ex:return dict(passed=False,violation=str(ex))


"""Complete P0081 current-TeX candidate check, including ALL inactive timing rows."""
import math,re
import numpy as np
from geographic_calibration import points81,road

DEFAULT_RULE='arrival[v,r] = requests[r].earliest_pickup; other unlisted variables = 0'

def check(data,result,spec,tolerance=1e-5):
    solution=result['solution']
    if solution['unlisted_arrival_rule']!=DEFAULT_RULE:raise ValueError('Unambiguous complete original-variable defaults required')
    values=solution['nonzero_original_variables']; req=data['requests'];veh=data['vehicles'];R=list(req);K=list(veh)
    Rs,Ks=set(R),set(K);station=data['station'];idx={a:i for i,a in enumerate(R)}
    origins={k:veh[k]['origin'] for k in K};p=np.array([req[a]['riders'] for a in R],dtype=float)
    e=np.array([req[a]['earliest_pickup'] for a in R],dtype=float)
    latest=np.array([req[a]['latest_station'] for a in R],dtype=float)
    service=np.array([req[a]['service_time'] for a in R],dtype=float);T=float(latest.max());P=float(p.sum());speed=data['speed']
    families={a:{} for a in ('x','y','departure','arrival','riders','excess_coriders','ride_time','excess_ride')}
    for name,value in values.items():
        m=re.fullmatch(r'(x|y|departure|arrival|riders|excess_coriders|ride_time|excess_ride)\[([^\[\]]+)\]',name)
        if not m or isinstance(value,bool) or not math.isfinite(float(value)):raise ValueError('Unknown/nonfinite candidate variable '+name)
        family=m[1];ids=tuple(m[2].split(','));value=float(value)
        if family=='x':valid=len(ids)==3 and ids[0] in Ks and ((ids[1]==origins[ids[0]] and ids[2] in Rs) or (ids[1] in Rs and ids[2] in Rs|{station} and ids[1]!=ids[2]))
        elif family=='arrival':valid=len(ids)==2 and ids[0] in Ks and ids[1] in Rs|{station}
        elif family in ('y','departure','riders'):valid=len(ids)==1 and ids[0] in Ks
        else:valid=len(ids)==1 and ids[0] in Rs
        if not valid or value<0:raise ValueError('Variable index/nonnegative domain violation '+name)
        if family in ('x','y') and value not in (0.,1.):raise ValueError('Constructed binary value must be exactly0/1')
        if family in ('riders','excess_coriders') and value!=round(value):raise ValueError('Integer domain violated '+name)
        families[family][ids]=value
    def val(f,*ids):
        if f=='arrival' and ids[1] in Rs:return families[f].get(tuple(ids),float(e[idx[ids[1]]]))
        return families[f].get(tuple(ids),0.)
    peak={};checked={}
    def test(label,values):
        arr=np.asarray(values,dtype=float)
        if not np.isfinite(arr).all():raise ValueError('Nonfinite residual '+label)
        amount=max(0.,float(arr.max(initial=0.)));peak[label]=max(peak.get(label,0.),amount);checked[label]=checked.get(label,0)+arr.size
        if amount>tolerance:raise ValueError(label+' violation '+str(amount))
    # The delivered distance generator is pinned by source hashes. This vectorized
    # expression equals every entry of its complete lazy Manhattan distance map.
    coords_map=points81(spec);coords=np.array([coords_map[a] for a in R]);factor=road((0,0),(1,0))
    travel=factor*np.abs(coords[:,None,:]-coords[None,:,:]).sum(axis=2)/speed
    direct=np.array([data['distance'][a][station]/speed for a in R]);active={}
    for (k,a,b),v in families['x'].items():
        if v:active.setdefault(k,[]).append((a,b))
    coverage=np.zeros(len(R));objective=0.;z=np.array([val('excess_ride',a) for a in R]);xi=np.array([val('ride_time',a) for a in R]);co=np.array([val('excess_coriders',a) for a in R])
    tolerance=float(tolerance)
    for k in K:
        edges=active.get(k,[]);out={};inc={}
        for a,b in edges:out[a]=out.get(a,0)+1;inc[b]=inc.get(b,0)+1
        assign=np.array([out.get(a,0) for a in R],dtype=float);incoming=np.array([inc.get(a,0) for a in R],dtype=float);coverage+=assign
        y=val('y',k);rho=val('riders',k);dt=val('departure',k);t0=val('arrival',k,station)
        tt=np.array([val('arrival',k,a) for a in R]);cfg=veh[k]
        test('3',np.abs(incoming-assign));test('4',[abs(y-out.get(origins[k],0)),abs(y-inc.get(station,0)),y-1])
        test('5',[abs(rho-float(p@assign)),rho-cfg['capacity']])
        test('6',rho-p-np.array([req[a]['acceptable_coriders'] for a in R])-P*(1-assign)-co)
        test('9_lower',e-tt);test('9_upper',tt-(latest-direct-service))
        test('10',t0-latest-T*(1-assign));test('11',t0-cfg['latest_station'])
        test('12',t0-tt-T*(1-assign)-xi);test('14',cfg['ready_time']-dt)
        # Full matrix for ALL request->request rows, not merely used routes.
        residual=tt[:,None]+service[:,None]+travel-T-tt[None,:]
        for a,b in edges:
            if a in Rs and b in Rs:residual[idx[a],idx[b]]+=T
        np.fill_diagonal(residual,0.);test('7_request_pairs',residual)
        to_station=tt+service+direct-T-t0
        for a,b in edges:
            if b==station:to_station[idx[a]]+=T
        test('7_station',to_station)
        from_origin=np.array([dt+data['distance'][origins[k]][a]/speed-T-tt[idx[a]] for a in R])
        for a,b in edges:
            if a==origins[k]:from_origin[idx[b]]+=T
        test('8',from_origin)
        objective+=data['fixed_cost']*y+data['distance_cost']*sum(data['distance'][a][b] for a,b in edges)
    test('2',np.abs(coverage-1));test('13',xi-np.array([req[a]['acceptable_ride'] for a in R])-z)
    for i,a in enumerate(R):
        penalty=data['penalties'][req[a]['group']];objective+=p[i]*(penalty['ride']*z[i]+penalty['coriders']*co[i])
    test('objective',abs(objective-float(result['objective_value'])))
    return {'passed':True,'complete_for_current_tex':True,'certificate_type':'all_original_rows_explicitly_evaluated',
            'row_family_max_violations':peak,'row_family_evaluations':checked,'objective_recomputed':float(objective),
            'all_vehicle_request_pairs_checked':len(K)*len(R),'all_vehicle_request_request_timing_rows_checked':len(K)*len(R)*(len(R)-1),
            'distance_equivalence':'Source-hash-pinned geographic_calibration.build81 returns road(a,b)=fixed calibration factor*L1 distance. Checker independently vectorizes the same complete coordinate data; no sampled arcs.',
            'complete_variable_domains':'Every explicit field validated; default arrivals are each requests unconditional earliest pickup; all other unlisted variables zero. Integer/binary/nonnegative domains and all window lower/upper bounds evaluated.',
            'optimality_claim':False}

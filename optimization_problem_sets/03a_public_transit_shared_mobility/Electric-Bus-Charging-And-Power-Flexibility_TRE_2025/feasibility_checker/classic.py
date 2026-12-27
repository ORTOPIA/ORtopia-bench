"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
from pathlib import Path
import json, sys, hashlib
from fractions import Fraction
HERE=Path(__file__).resolve().parent
SOLVER=HERE.parent/'solver_code'

def _cyclic_primal(d, submitted, digest):
    """Replay a shared-station cyclic operating plan, not its optimality claim."""
    import math
    import numpy as np

    class Violation(ValueError):
        pass

    def need(ok, why):
        if not ok:
            raise ValueError(why)

    def require(ok, why):
        if not ok:
            raise Violation(why)

    def num(x):
        need(type(x) in (int,float) and math.isfinite(x), 'Expected finite numeric decision')
        return float(x)

    def given(seq, n):
        need(type(seq) is list and len(seq)==n,'Wrong time or line dimension')
        return np.array([num(x) for x in seq])

    def scalar(x):
        return float(Fraction(x))

    def array(seq):
        return np.array([scalar(x) for x in seq])

    def verify():
        c,night=submitted['certificate'],submitted['cyclic_certificate']
        for rec in (c,night):
            need(rec.get('input_sha256',digest)==digest and rec.get('instance_sha256',digest)==digest,
                 'Wrong nested input checksum')
        chains=night['routes']
        need(c['routes']==chains and night['arcs']==c['arcs'],'Ambiguous cyclic fleet')
        need(all(type(r) is list and r and all(type(j) is int for j in r) for r in chains),
             'Expected nonempty integer trip chains')
        require(sorted(j for r in chains for j in r)==d['service_trips'],'Trips covered incorrectly')
        arcs=[[i,j] for r in chains for i,j in zip(d['origin']+r,r+d['destination'])]
        need(sorted(map(str,arcs))==sorted(map(str,c['arcs'])),'Fleet arcs conflict with routes')
        ready=[t+u+v for t,u,v in zip(d['end'],d['service_duration'],d['deadhead_duration'])]
        overlap=max(sum(a<=h<b for a,b in zip(d['start'],ready)) for h in d['start'])
        require(all(ready[i]<=d['start'][j] for r in chains for i,j in zip(r,r[1:])),
                'Consecutive trips overlap including service and deadhead')
        need(len(chains)==c['fleet_size']==night['fleet_size']==overlap,'Not a minimum-fleet certificate')
        a,e=d['apdn'],d['electric_bus']
        times=e['time_minutes'];lookup={t:i for i,t in enumerate(times)}
        n=len(a['nodes']);T=len(times)
        need(a['branches']==[[i,i+1] for i in range(1,n)] and not any(a['capacitor_kvar']),
             'Expected radial chain without fixed shunt injections')
        limits={int(k):num(v) for k,v in e['terminals_kw'].items()}
        depot=e['return_depot'];limits[depot]=num(e['depot_kw'])
        top=e['battery_kwh']*scalar(e['upper_soc']);floor=e['battery_kwh']*scalar(e['lower_soc'])
        rate=scalar(e['rate_kwh_km'])
        loads=np.zeros((T,n))
        records={}
        indexed='vehicles' in night
        if indexed:
            need(c==night and num(c['terminal_kw'])==0 and len(c['vehicles'])==len(chains),
                 'Expected constant depot power and zero terminal charging')
            part=c
            need(len(c['z'])==len(d['service_trips']),'Wrong battery vector length')
            for b,r in enumerate(chains):
                v=c['vehicles'][b]
                need(v['trips']==r,'Vehicle trips conflict with routes')
                for j in r:
                    if j==r[-1]:
                        records[b,j]=(depot,[(t,v['depot_kw']) for t in v['active_minutes']],c['z'][j],v['r'])
                    else:
                        records[b,j]=(e['terminal_apdn_node'][j],[],c['z'][j],None)
        else:
            part=night['shared']
            need(part==c['shared'] and part['shared_capacity'] is True and
                 c['power_rule']=='[minute,kW] pairs; omitted samples zero','Expected shared cyclic powers')
            for row in part['charging']:
                b,j=row['vehicle'],row['after_trip']
                need(type(b) is int and type(j) is int and (b,j) not in records,
                     'Duplicate or unidentified vehicle-trip power')
                records[b,j]=(row['node'],row['power_kw'],row['z_kwh'],row.get('r_kwh'))
        need(set(records)=={(b,j) for b,r in enumerate(chains) for j in r},'Incomplete charging records')
        midnight=0
        for b,r in enumerate(chains):
            depart=d['start'][r[0]]-e['outbound_minutes'][r[0]]
            ret=d['end'][r[-1]]+e['inbound_minutes'][r[-1]]
            soc=top
            for k,j in enumerate(r):
                site,powers,z,arrival=records[b,j]
                distance=e['outbound_minutes'][j]/2 if not k else scalar(e['deadhead_after_trip_km'][r[k-1]])
                soc-=rate*(distance+scalar(e['service_km'][j]))
                require(abs(soc-num(z))<=1e-8,f'Wrong battery after trip {j}')
                last=k==len(r)-1
                if last:
                    soc-=rate*e['inbound_minutes'][j]/2
                    require(abs(soc-num(arrival))<=1e-8,f'Incorrect depot arrival energy, bus {b}')
                require(floor-1e-8<=soc<=top+1e-8,f'Battery outside bounds, trip {j}')
                require(site==(depot if last else e['terminal_apdn_node'][j]),f'Wrong charger, trip {j}')
                seen=set()
                for t,raw in powers:
                    need(type(t) is int and t in lookup and t not in seen,'Duplicate or off-grid minute')
                    seen.add(t)
                    if last:
                        allowed=(t-ret)%1440<=1440+depart-ret
                        midnight+=int(t<ret and num(raw)>0)
                    else:
                        allowed=d['end'][j]+d['deadhead_duration'][j]<=t<=d['start'][r[k+1]]-d['deadhead_duration'][r[k+1]]
                    power=num(raw)
                    require(0<=power<=limits[site]+1e-8 and (allowed or not power),
                            f'Charging time or power violation, bus {b}, minute {t}')
                    loads[lookup[t],site-1]+=power
                    soc+=power/T
                require(soc<=top+1e-8,f'Battery overcharge after trip {j}')
            require(abs(soc-top)<=1e-8,f'Incomplete overnight recharge, bus {b}')
        for site,cap in limits.items():
            require(loads[:,site-1].max()<=cap+1e-8,f'Shared station {site} over capacity')
        if indexed:
            need(np.max(np.abs(given(c['depot_total_kw'],T)-loads[:,depot-1]))<=1e-8,
                 'Depot total conflicts with individual powers')
        # Under a uniform offer equal to compensation, a balanced response
        # achieves zero follower cost. Any unserved demand adds a nonnegative cost.
        comp=scalar(a['customer_compensation_per_kwh'])
        need(num(c['lambda_all_registered' if indexed else 'lambda_all'])==comp
             and num(c['unregistered_response'])==num(c['capacitor_kvar'])==0
             and scalar(a['unserved_compensation_per_kwh'])>=0,'Unsupported follower or shunt rule')
        if not indexed:
            need(c['pv']=='full available capped at nameplate' and
                 c['flow_rule']=='Start I=36 everywhere. Solve P,Q backwards and V forwards as stated. Repeat I=(P^2+Q^2)/V+1e-7 and recompute flows and voltages nine times.',
                 'Unrecognized power-flow or generation rule')
        f=array(a['demand_factors']);mp=array(a['market_base_price'])
        p0=array(a['active_peak_kw']);q0=array(a['reactive_peak_kvar'])
        r=array(a['r_pu']);x=array(a['x_pu'])
        v0=scalar(a['source_voltage_magnitude_pu'])**2
        vmin=scalar(a['voltage_min_magnitude_pu'])**2;vmax=scalar(a['voltage_max_magnitude_pu'])**2
        cap=f*scalar(a['individual_hour_cap_fraction'])
        budget=f.sum()*scalar(a['shifted_or_curtailed_total_fraction'])
        need(len(part['scenarios'])==len(a['scenarios']),'Missing power scenarios')
        econ=0.
        claims=[]
        def claim(obj,key,expected):
            x=obj.get(key)
            if type(x) not in (int,float) or not math.isfinite(x) or abs(x-expected)>1e-7:
                claims.append(key)
        claim(c,'procurement_cost',len(chains)*d['procurement_unit_cost'])
        if indexed:
            claim(c,'total_energy_kwh',float(loads.sum()/T))
            for v in c['vehicles']:
                claim(v,'depot_energy_kwh',v['depot_kw']*len(v['active_minutes'])/T)
        for idx,(scenario,row) in enumerate(zip(a['scenarios'],part['scenarios'])):
            pm,sm=scenario['price_multiplier'],scenario['pv_multiplier']
            pv=a['pv_capacity_kw']*np.minimum(1,array(a['availability_by_minute'])*scalar(sm))
            if indexed:
                need((pm,sm)==(row['price_multiplier'],row['pv_multiplier']),'Wrong scenario order')
                resp=c['response_by_price_multiplier'][pm]
                cut=given(resp['C_per_peak_kw'],T);shift=given(resp['S_per_peak_kw'],T)
                pv=given(c['pv_kw_per_site_by_multiplier'][sm],T)
                avail=a['pv_capacity_kw']*np.minimum(1,array(a['availability_by_minute'])*scalar(sm))
                require(np.all((pv>=0)&(pv<=avail+1e-9)),'PV bound violation')
                need(num(c['U'])==0,'Unserved demand needs separate follower proof')
            else:
                cut=given(row['C_per_peak'],T);shift=given(row['S_per_peak'],T)
                need(num(row['U'])==0,'Unserved demand needs separate follower proof')
            require(np.all((cut>=0)&(shift>=0)&(cut<=cap+1e-10)&(shift<=cap+1e-10))
                    and abs(cut.sum()-shift.sum())<=1e-9 and cut.sum()<=budget+1e-9,
                    f'Demand response bound or balance, scenario {idx}')
            demand=(f-cut+shift)[:,None]*p0+loads
            demand[:,np.array(a['pv_nodes'])-1]-=pv[:,None]
            cost=(mp*scalar(pm)*demand.sum(axis=1)).sum()+comp*cut.sum()*p0.sum()
            claim(row,'cost',cost)
            econ+=scalar(scenario['probability'])*cost
            # The registered line b carries the suffix starting at b, as in
            # verify_coupled.economic_and_grid. Include the tail node once.
            P0=np.cumsum(demand[:,::-1],axis=1)[:,::-1][:,:-1]/a['base_kva']
            Q0=f[:,None]*np.cumsum(q0[::-1])[::-1][:-1]/a['base_kva']
            if indexed:
                ids=row['I_index'];table=c['I_by_index']
                need(len(ids)==T and all(type(i) is int and 0<=i<len(table) for i in ids),
                     'Unknown current row')
                current=np.stack([given(table[i],n-1) for i in ids])
            else:
                current=np.full_like(P0,36.)
            for step in range(1 if indexed else 10):
                P=P0+np.cumsum((r*current)[:,::-1],axis=1)[:,::-1]
                Q=Q0+np.cumsum((x*current)[:,::-1],axis=1)[:,::-1]
                V=v0-np.cumsum(2*(r*P+x*Q)+(r*r+x*x)*current,axis=1)
                sending=np.concatenate((np.full((T,1),v0),V[:,:-1]),axis=1)
                if not indexed and step<9:
                    need(np.all(sending>0),'Undefined flow iteration')
                    current=(P*P+Q*Q)/sending+1e-7
            require(np.all((V>=vmin)&(V<=vmax)&(current>=0)&(sending*current>=P*P+Q*Q)),
                    f'Voltage, current or cone violation, scenario {idx}')
            claim(row,'min_V',min(float(V.min()),v0))
            claim(row,'max_V',max(float(V.max()),v0))
        claim(part,'objective',econ)
        claim(submitted,'objective',econ)
        return float(econ),midnight,sorted(set(claims))

    try:
        cost,midnight,claims=verify()
    except Violation as exc:
        return dict(passed=False,feasibility_passed=False,category='constraint_violation',reason=str(exc))
    except (KeyError,TypeError,IndexError,ValueError,OverflowError,ZeroDivisionError) as exc:
        return dict(passed=None,feasibility_passed=None,reason=f'Incomplete cyclic dispatch: {exc}')
    return dict(passed=None,feasibility_passed=True,optimality_passed=None,
                verification_scope='Cyclic shared-station schedule and positive-payment operating cost',
                cyclic_shared_cost=cost,after_midnight_slots=midnight,objective_verified=False,
                cyclic_claim_discrepancies=claims,
                reason='Cyclic shared-station plan feasible. Finite-day, relaxed and optimality certificates unverified.')


def check(pid,instance,solution,scratch):
    if not __debug__:
        return dict(passed=None,category='check_error',reason='Verification requires Python assertions')
    raw=instance.read_bytes()
    data=json.loads(raw)
    submitted=json.loads(solution.read_bytes())
    digest=hashlib.sha256(raw).hexdigest()
    if submitted.get('schema_version')=='benchmark.template.v1':
        if submitted.get('instance_sha256')!=digest or submitted.get('problem_id')!=pid or not isinstance(submitted.get('decisions'),dict):
            return dict(passed=False,reason='Invalid identity or decisions')
        submitted=submitted['decisions']
    if submitted.get('instance_sha256',digest)!=digest or submitted.get('input_sha256',digest)!=digest:
        return dict(passed=False,reason='Wrong instance')
    submitted.pop('instance_sha256',None)
    if 'objective_value' in submitted and 'objective' in submitted and submitted['objective_value']!=submitted['objective']:
        return dict(passed=False,reason='Conflicting objective fields')
    metadata={'instance_id','input_sha256','objective','objective_value','status','sense','problem_id','lower_bound','upper_bound','objective_interval'}
    if not any(k not in metadata and v is not None and v!=[] and v!={} and v!='' for k,v in submitted.items()):
        return dict(passed=False,category='format_error',reason='Supply nonempty decision variables')
    case=(data.get('metadata') or {}).get('instance_id',data.get('instance_id',data.get('case',data.get('id'))))
    if submitted.get("instance_id",case)!=case:
        return dict(passed=False,reason="Wrong case identifier")
    from shutil import copytree
    target=scratch/'archive'
    def ignore(parent,names):
        return [n for n in names if n.startswith('.') or n=='__pycache__' or (not n.endswith('.py') and not (Path(parent)/n).is_dir())]
    copytree(SOLVER/'source',target,ignore=ignore)
    if (HERE/'archive').is_dir():
        copytree(HERE/'archive',target,dirs_exist_ok=True)
    sys.path.insert(0,str(target))
    import publication_check
    if (isinstance(submitted.get('cyclic_certificate'),dict)
            and 'routes' in submitted['cyclic_certificate'] and isinstance(submitted.get('certificate'),dict)):
        return _cyclic_primal(data,submitted,digest)
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_01'
        submitted['status']='certified_original_positive_payment_optima'
        if 'objective_value' in submitted: submitted.setdefault('objective', submitted['objective_value'])
        submitted.pop('objective_value',None)
        if 'certificate' not in submitted:
            import power_night
            # Charge recourse is conditional on the candidate's trip chains.
            # Never use the witness schedule stored by an instance generator.
            chains=submitted['energy_chains']
            verified={name:publication_check.economic_and_grid(data,submitted,name)
                      for name in ('shared_charging','individual_charging_relaxation')}
            contributions={Fraction(row['global_value_original_positive_payment'])-Fraction(submitted[name]['cost'])
                           for name,row in verified.items()}
            if len(contributions)!=1:
                return dict(passed=False,reason='Inconsistent external load and demand response cost')
            fixed=contributions.pop()
            base={'expected_external_load_pv_and_dr_cost':str(fixed)}
            bound=dict(data,transit_witness={'chains':[{'chain':chain} for chain in chains]})
            modes=('individual','shared','unmasked_individual')
            result={}
            for mode in modes:
                part=power_night.unmasked(bound) if mode=='unmasked_individual' else power_night.network(bound,mode)
                part=json.loads(json.dumps(part))
                part['market_and_follower_payment']=str(fixed+Fraction(part['energy_cost']))
                report=publication_check.check_night(data,dict(actual_chains=chains),mode,part,base)
                result[mode]=report['attained_economic_value']
            return dict(passed=result==submitted['objective'],scope='Daytime primal and dual, cyclic recourse rebuilt for the submitted chains and independently verified',
                        cyclic_schedule_reconstructed=True,verified_components=result)
    candidate=scratch/'submitted.json'
    candidate.write_text(json.dumps(submitted,allow_nan=False))
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res

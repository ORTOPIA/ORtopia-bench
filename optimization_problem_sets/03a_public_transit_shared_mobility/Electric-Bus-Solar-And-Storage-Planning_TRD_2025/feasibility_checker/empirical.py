"""P0173 I011. Independent checker for the original heterogeneous charger formulation.
This port reads a count per site and type and assigns each depot event to an installed
charger. Charging and trip choices are shared by all scenarios. Uses exact arithmetic.
"""
from fractions import Fraction as Q
from pathlib import Path as P
import json,sys,hashlib,copy
IN='5f2327b2a72f5023dca8737cc294ca4e5765ad029ea25a0eb58c090c82ac3688'
MODEL='cc0127f04456ee94a7e5439f34bbf832fdfddfd0dc67784b60baca825eaf518b'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def dump(p,o):P(p).write_text(json.dumps(o,ensure_ascii=False,indent=1,default=str)+'\n')
def validate(c,d):
    n=len(c['trips']);H=c['H'];K=c['charger_profile_kW']
    assert n==73 and H==1440 and len(c['leaves'])==len(c['scenario_dates'])==3
    S=range(3)
    assert c['scenario_probability']=='1/3' and len(K)==6
    nt=d['charger_counts_by_type']
    assert len(nt)==3 and all(len(row)==len(K) and all(0<=z<=n and type(z)==int for z in row) and sum(row)<=n for row in nt)
    cap=[sum(a*b for a,b in zip(row,K))for row in nt]
    assert max(cap)<=c['site_charger_cap_kW']
    costs=Q(c['PVF'])*(c['bus_EUR']*len(d['routes'])+sum(sum(a*b for a,b in zip(row,c['charger_cost_EUR'])) for row in nt))
    power=[[0]*H for _ in S];occ=[[0]*H for _ in S];depot=[[] for _ in range(H)]
    seen=[]; A=c['trips']; road=c['road_Wh']; travel=c['road_minutes']
    floor=c['lower_bus_Wh'];top=c['upper_bus_Wh']
    kwh=0;dead=0;idle_soc=0;chains=0;events=0
    for route in d['routes']:
        assert len(route)>0
        prev=0;available=top
        for j,r in enumerate(route):
            idx=r['trip'];seen.append(idx);t=A[idx]
            assert type(idx)==int and 0<=idx<n
            src=t['origin'];dest=t['dest'];travel_energy=road[prev][src]
            dead+=travel_energy
            post=Q(r['q_Wh'])
            assert floor<=post<=available-travel_energy-t['energy_Wh']
            idle_soc+=available-travel_energy-t['energy_Wh']-post
            end=(j+1==len(route))
            site=0 if end else dest
            if end:
                q=Q(r['q_d_Wh'])
                assert floor<=q<=post-road[dest][0]
                dead+=road[dest][0]
                idle_soc+=post-road[dest][0]-q
                begin=t['e']+travel[dest][0];finish=H
            else:
                q=post
                nxt=A[route[j+1]['trip']]
                begin=t['e']+travel[dest][nxt['origin']];finish=nxt['b']
                assert begin<=finish
                chains+=1
            occupied=set()
            for m,wh in r['minute_Wh']:
                assert type(m)==int and begin<=m<finish and m not in occupied
                assert type(wh)==int and 0<60*wh<=c['bus_charge_W']
                occupied.add(m);events+=1
                q+=wh;kwh+=wh;occ[site][m]+=1;power[site][m]+=60*wh
                if end:depot[m].append(60*wh)
            if end:assert q>=top
            else:assert q<=top
            prev=dest;available=q
    assert sorted(seen)==list(range(n))
    assert chains==n-len(d['routes'])
    assert kwh>=sum(t['energy_Wh']for t in A)+dead
    for b in S:
        assert max(occ[b])<=sum(nt[b])
        assert max(power[b])<=1000*cap[b]
    plugs=sorted([1000*p for p,count in zip(K,nt[0])for _ in range(count)],reverse=True)
    for row in depot:assert all(a<=b for a,b in zip(sorted(row,reverse=True),plugs))
    eta=Q(c['storage_efficiency']); vmax=1000*c['grid_cap_kW']; raw=0
    assert len(d['scenario_energy_W'])==len(d['PV_BES_kW_kWh'])==3
    assert set(d['implicit'])=={'site_activation','PV_BES_activation','reactive_compensation','storage_mode','charger_assignment'}
    assert d['implicit']==implicit
    report=[];req=[];profile_limits=[]
    for b in S:
        leaf=c['leaves'][b]
        resistance=Q(leaf['r_ohm']);reactance=Q(leaf['x_ohm']);den=1000000*Q(leaf['base_kV'])**2
        assert resistance>0 and reactance>0 and 0<=c['QC_limit_kvar']
        pv,bat=map(Q,d['PV_BES_kW_kWh'][b])
        assert 0<=pv<=c['cap_PV_kW'] and 0<=bat<=c['cap_BES_kWh']
        costs+=Q(c['PVF'])*(pv*c['solar_EUR_kWp']+bat*c['storage_EUR_kWh'])
        assert len(d['scenario_energy_W'][b])==3
        minpv=minbat=Q(0);robust=vmax
        for w in S:
            series=d['scenario_energy_W'][b][w]
            rows={z[0]:z[1:] for z in series}
            assert len(rows)==len(series) and all(type(m)==int and 0<=m<H for m in rows)
            vlow=Q(2);vhigh=Q(0);e=Q(0);grid=0;over=0
            for m in range(H):
                p,charge,discharge,g=rows.get(m,(0,0,0,0))
                assert all(type(i)==int and i>=0 for i in (p,charge,discharge,g))
                assert charge*discharge==0 and max(charge,discharge)<=500*bat
                rho=Q(c['solar_J_cm2_tenths'][w][m//10],600)*Q(c['PV_performance_ratio'])
                assert p+charge<=1000*pv*rho
                if rho:minpv=max(minpv,(p+charge)/(1000*rho))
                load=power[b][m]
                assert p+g+discharge>=load and g<=vmax
                over+=p+g+discharge-load
                e+=Q(charge,60)*eta-Q(discharge,60)/eta
                assert -400*bat<=e<=400*bat
                minbat=max(minbat,Q(max(charge,discharge),500),abs(e)/400)
                L=leaf['base_load_W'][m//15]
                flow=p+discharge-load;active=flow-L;reactive=-Q(33,100)*L
                voltage=1+(resistance*active+reactance*reactive)/den
                assert abs(active)<=vmax and abs(reactive)<=vmax and Q(9,10)<=voltage<=Q(105,100)
                vlow=min(vlow,voltage);vhigh=max(vhigh,voltage)
                # Maximal constant upper envelope for arbitrary nonnegative base-load profiles.
                assert abs(flow)<=vmax and 1+resistance*flow/den<=Q(105,100)
                robust=min(robust,vmax+flow,(den/10+resistance*flow)/(resistance+reactance*Q(33,100)))
                raw+=g*c['tariff_microEUR_kWh'][m//60];grid+=g
            assert e>=0
            report.append(dict(site=b,weather=w,grid_kWh=grid/60000,surplus_kWh=over/60000,terminal_margin_Wh=float(e),voltage_range=[float(vlow),float(vhigh)]))
        assert robust>=max(leaf['base_load_W'])
        req.append([minpv,minbat])
        profile_limits.append(dict(registered_peak_W=max(leaf['base_load_W']),valid_for_all_loads_from_zero_to_W=int(robust)))
    return costs+Q(raw,180000000000),dict(bus_count=len(d['routes']),services=n,connections=chains,scenarios=3,energy_rows=9*H,charger_events=events,site_power_kW=cap,actual_peak_W=[max(r)for r in power],charge_Wh=kwh,deadhead_Wh=dead,trip_Wh=sum(r['energy_Wh']for r in A),discarded_Wh=str(idle_soc),minimum_pv_battery=req,capital=costs,energy=Q(raw,180000000000),profiles=report,robust_peak=profile_limits)
implicit=dict(site_activation='1 for positive plug count',PV_BES_activation='1 for installed assets',reactive_compensation='all zero',storage_mode='charge if and only if positive charging power',charger_assignment='depot loads descending to descending ratings; terminal power pooled')
def convert(x,packet):
    d=copy.deepcopy(packet['decisions'])
    pw=d.pop('charger_kW_by_site') if 'charger_kW_by_site' in d else [d.pop('charger_kW')]*3
    nums=d.pop('charger_count')
    assert len(pw)==len(nums)==3 and all(j in x['charger_profile_kW']for j in pw)
    d['charger_counts_by_type']=[[n*(u==j)for j in x['charger_profile_kW']]for u,n in zip(pw,nums)]
    d['implicit']=implicit
    return d
def check(pid,instance,solution,scratch=None):
    if not __debug__:raise RuntimeError('assertions required')
    try:
        assert pid=='P0173' and sha(instance)==IN
        s=rd(solution)
        assert s['instance_sha256']==IN and s['instance_id']=='I011' and s['problem_id']==pid
        c=rd(instance)
        d=s['decisions']
        v,_=validate(c,d if 'charger_counts_by_type' in d else convert(c,s))
        return dict(passed=True,exact=str(v),value=float(v),optimality_checked=False)
    except (ValueError,ArithmeticError,AssertionError,TypeError,KeyError,IndexError) as ex:
        return dict(passed=False,error=str(ex) or 'primal check failed')

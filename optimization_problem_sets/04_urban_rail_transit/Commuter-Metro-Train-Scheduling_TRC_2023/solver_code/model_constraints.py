"""Numerical certificate for every group of the current P0154 model, including Appendix C."""
import math,itertools
def check_solution(data,answer):
    if data.get('commuter_calendar_encoding')=='independent_train_phase_switches_v1' and 'decision_values' in answer:
        import commuter_phase_plan
        return commuter_phase_plan.check(data,answer)
    d=data['completed_model'];trains=answer['trains'];nsec=len(d['durations']);tol=1e-6;groups={};errors=[];indicator_values=[]
    def finite(x):
        if isinstance(x,dict):return all(finite(v) for v in x.values())
        if isinstance(x,(list,tuple)):return all(finite(v) for v in x)
        return not isinstance(x,(int,float)) or math.isfinite(x)
    if not finite(answer):return {'passed':False,'errors':['nonfinite candidate']}
    def check(group,violation):
        violation=max(0.,float(violation));g=groups.setdefault(group,{'count':0,'maximum_violation':0.});g['count']+=1;g['maximum_violation']=max(g['maximum_violation'],violation)
        if violation>tol and len(errors)<50:errors.append(group)
    def eq(g,a,b):check(g,abs(a-b))
    def le(g,a,b):check(g,a-b)
    def ok(g,value):check(g,0 if value else 1)
    expected=sum(sum(x.values()) for x in d['directions']);ok('train_count',len(trains)==expected)
    keys=[(t['direction'],t['id']) for t in trains];ok('unique_train_ids',len(set(keys))==len(keys));bykey=dict(zip(keys,trains))
    bound=sum(d['durations'])+(expected+1)*d['hmax'];M=bound+sum(d['durations'])+d['hmax']+d['delta']+max(d['speed_limits'])/d['emergency_braking']+1
    links=[tuple(q) for q in answer['consecutive_order_links']];ok('binary_x_unique',len(set(links))==len(links));linkset=set(links)
    ok('link_domain',all(len(link)==3 and link[0] in range(len(d['directions'])) for link in links))
    for t in trains:
        ts=t['times'];ps=t['speed_profiles'];ok('complete_time_profile',len(ts)==nsec+1 and len(ps)==nsec)
        if len(ts)!=nsec+1 or len(ps)!=nsec:continue
        for q in ts:le('time_nonnegative',0,q);le('time_upper',q,bound);eq('integer_time',q,round(q))
        eq('initial_speed',ps[0]['v_in'],0);eq('terminal_speed',ps[-1]['v_out'],0)
        for s,p in enumerate(ps):
            eq('section_identity',p['section'],s);eq('running_time',ts[s+1]-ts[s],d['durations'][s]);eq('duration_metadata',p['duration'],d['durations'][s]);eq('length_metadata',p['length'],d['lengths'][s])
            a,b=p['acceleration'],p['deceleration'];vin,vc,vout=p['v_in'],p['v_cru'],p['v_out'];bc,ec=p['t_bc'],p['t_ec']
            for q in [bc,ec]:eq('integer_phase_time',q,round(q));le('phase_time_bound',0,q);le('phase_time_bound',q,bound)
            le('phase_order',ts[s],bc);le('phase_order',bc,ec);le('phase_order',ec,ts[s+1])
            for v in [vin,vc,vout]:le('velocity_bounds',0,v);le('velocity_bounds',v,d['speed_limits'][s])
            le('acceleration_bounds',0,a);le('acceleration_bounds',a,d['acceleration_limit']);le('deceleration_bounds',-d['deceleration_limit'],b);le('deceleration_bounds',b,0)
            eq('acceleration_equality',vc,vin+a*(bc-ts[s]));eq('deceleration_equality',vout,vc+b*(ts[s+1]-ec))
            distance=.5*(vin+vc)*(bc-ts[s])+vc*(ec-bc)+.5*(vc+vout)*(ts[s+1]-ec);eq('distance_equality',distance,d['lengths'][s])
            if s+1<nsec:eq('velocity_continuity',vout,ps[s+1]['v_in'])
            ii=[int(vin<=vc),int(vin==vc),int(vin>=vc),int(vc<=vout),int(vc==vout),int(vc>=vout)]
            indicator_values.append({'train':[t['direction'],t['id']],'section':s,'iota':ii,'vmax':max(vin,vc,vout)})
    for direction,cnt in enumerate(d['directions']):
        group=sorted([t for t in trains if t['direction']==direction],key=lambda t:(t['times'][0],t['id']))
        ok('common_count',sum(t['type']=='common' for t in group)==cnt['common']);ok('through_count',sum(t['type']=='through' for t in group)==cnt['through'])
        ids={t['id'] for t in group};local=[l for l in links if l[0]==direction];ok('link_endpoints',all(a in ids and b in ids and a!=b for _,a,b in local))
        ok('direct_successor_definition',set(local)=={(direction,a['id'],b['id']) for a,b in zip(group,group[1:])})
        eq('link_cardinality',len(local),max(0,len(group)-1))
        rank={t['id']:i for i,t in enumerate(group)}
        for t in group:
            i=t['id'];succ=[b for _,a,b in local if a==i];pred=[a for _,a,b in local if b==i]
            le('outgoing_degree',len(succ),1);le('incoming_degree',len(pred),1)
            B=sum(int(bykey[direction,j]['type']=='through') for j in succ)
            B+=sum(int(bykey[direction,jj]['type']=='through') for j in succ for _,a,jj in local if a==j and jj not in [i,j])
            if t['type']=='common':eq('common_successor_type_rule',B,len(succ))
            else:le('through_successor_type_rule',B,1)
        for a,b in itertools.permutations(group,2):
            lam=int(rank[a['id']]<rank[b['id']]);x=int((direction,a['id'],b['id']) in linkset);xr=int((direction,b['id'],a['id']) in linkset)
            le('x_order_link',x,lam)
            ta,tb=a['times'],b['times']
            le('origin_headway_lower',tb[0]+d['hmin']-lam*M,ta[0]);le('origin_headway_upper',ta[0],tb[0]+d['hmax']+lam*M+(1-xr)*M)
            for s in range(nsec):
                if s not in d['moving_sections']:le('fixed_block',tb[s]+d['durations'][s]+d['delta']-lam*M,ta[s])
                sp=s if s in d['moving_sections'] else s+1
                if sp>=nsec or (s not in d['moving_sections'] and sp in d['moving_sections']):continue
                checktheta=int(ta[sp+1]>=tb[s]);hattheta=int(ta[sp+1]<=tb[s+1]);zeta=checktheta*hattheta*lam
                le('theta_check_upper',tb[s]-ta[sp+1],M*(1-checktheta));le('theta_check_lower',1-(M+1)*checktheta,tb[s]-ta[sp+1])
                le('theta_hat_upper',ta[sp+1]-tb[s+1],M*(1-hattheta));le('theta_hat_lower',1-(M+1)*hattheta,ta[sp+1]-tb[s+1])
                le('zeta_lower',checktheta+hattheta+lam-2,zeta)
                for q in [checktheta,hattheta,lam]:le('zeta_upper',zeta,q)
                p=b['speed_profiles'][s];vin,vc,vout=p['v_in'],p['v_cru'],p['v_out'];ii=[int(vin<=vc),int(vin==vc),int(vin>=vc),int(vc<=vout),int(vc==vout),int(vc>=vout)];vmax=max(vin,vc,vout)
                for ia,ib in [(1,4),(3,6),(2,5),(1,5),(2,6),(1,6)]:le('safety_34_pair_%d_%d'%(ia,ib),vmax/d['emergency_braking']+d['delta']-(3-ii[ia-1]-ii[ib-1]-zeta)*M,tb[s+1]-ta[sp+1])
    objective=sum(t['times'][-1] for t in trains)
    eq('objective',answer['objective'],objective)
    return {'passed':not errors,'objective_recomputed':objective,'errors':errors,'groups':groups,'appendix_C_indicators':indicator_values,'time_upper_bound':bound,'M':M,'scope':'all running/order/headway/link/type domains, complete speed/kinematic/boundary groups, both ordered Q directions, exact six indicators and all six safety34 pairs'}

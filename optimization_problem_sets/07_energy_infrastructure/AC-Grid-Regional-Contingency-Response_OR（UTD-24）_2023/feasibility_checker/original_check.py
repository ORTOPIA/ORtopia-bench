"""Independent original-row witness audit for paper 15. Standard library only.

Does not import generator, solver, Gurobi, or a numerical optimization package.
AC flow is evaluated from the complex two-port admittance, independently of
the generator's polar sine/cosine implementation and solver's quadratic form.
"""
import argparse
import cmath
import copy
import hashlib
import json
import math
from pathlib import Path


def check(data, witness=None, tolerance=1e-7, enforce_generation_provenance=True):
    raw=data['raw']; sb=data['system']['sbase']
    w=witness if witness is not None else data['metadata']['generation_validation']['witness']
    if enforce_generation_provenance:
        contract=data['metadata']['generation_validation']['quality_contract']
        def canonical_hash(x):
            return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False).encode('ascii')).hexdigest()
        frozen=copy.deepcopy({key:data[key] for key in ('system','raw','penalty')})
        for rec in frozen['raw']['buses'].values():
            for key in ('NVLO','NVHI','EVLO','EVHI'):rec.pop(key,None)
        for rec in frozen['raw']['generators'].values():
            for key in ('PB','PT','QB','QT'):rec.pop(key,None)
        for rec in frozen['raw']['lines'].values():
            for key in ('RATEA','RATEC'):rec.pop(key,None)
        for rec in frozen['raw']['transformers'].values():
            for key in ('RATA1','RATC1'):rec.pop(key,None)
        for rec in frozen['raw']['switched_shunts'].values():rec.pop('B',None)
        assert canonical_hash(frozen)==contract['frozen_data_sha256'],'Frozen non-bound primary data changed'
        if witness is None:
            fields=('v','theta','b','p','q','Delta')
            prebound={'base':{key:w['base'][key] for key in fields},'contingencies':{k:{key:st[key] for key in fields} for k,st in w['contingencies'].items()}}
            assert canonical_hash(prebound)==contract['pre_bound_witness_sha256'],'Witness controls changed after bound calibration'
    assert sb>0 and math.isfinite(sb)
    I=list(raw['buses']);K=list(raw['contingencies'])
    assert K and set(w['contingencies'])==set(K)
    active={typ:[k for k,r in raw[fam].items() if r[flag]==1] for typ,fam,flag in [('line','lines','ST'),('transformer','transformers','STAT'),('generator','generators','STAT')]}
    assert set(w['cost'])==set(active['generator'])
    metrics={};failures=[]
    def finite(x):
        assert isinstance(x,(int,float)) and math.isfinite(x),'Nonfinite mathematical value'
        return x
    def record(family,violation,location):
        finite(violation)
        value=metrics.setdefault(family,{'checked':0,'maximum_absolute_violation':0.,'worst_location':None})
        value['checked']+=1
        if violation>value['maximum_absolute_violation']:
            value['maximum_absolute_violation']=violation;value['worst_location']=location
        if violation>tolerance:failures.append({'family':family,'location':location,'violation':violation})
    def eq(f,a,b,where):record(f,abs(finite(a)-finite(b)),where)
    def le(f,a,b,where):record(f,max(0.,finite(a)-finite(b)),where)
    def bounds(f,x,lo,hi,where):le(f,lo,x,where);le(f,x,hi,where)
    prices=[1000*sb,5000*sb,1e6*sb];caps=[2/sb,50/sb,None]
    assert data['penalty']['delta']==.5 and data['penalty']['segments']==[1,2,3]
    for kind in 'PQS':
        assert data['penalty']['table'][kind+'ViolMax']==[2,50,'+inf']
        assert data['penalty']['table'][kind+'ViolCost']==[1000,5000,1000000]
    def segments(entry,where):
        assert set(entry)=={'aggregate','segments'} and len(entry['segments'])==3
        le('aggregate_nonnegative',0,entry['aggregate'],where)
        eq('segment_aggregation',entry['aggregate'],math.fsum(entry['segments']),where)
        for j,value in enumerate(entry['segments']):
            le('segment_nonnegative',0,value,where+':'+str(j))
            if caps[j] is not None:le('segment_cap',value,caps[j],where+':'+str(j))
        return math.fsum(p*x for p,x in zip(prices,entry['segments']))
    load={i:[0.,0.] for i in I};fixed={i:[0.,0.] for i in I};shunt={i:[0.,0.] for i in I}
    for family,target,fields in [('loads',load,('PL','QL')),('fixed_shunts',fixed,('GL','BL'))]:
        for rec in raw[family]:
            if rec['STATUS']==1:
                for j,f in enumerate(fields):target[str(rec['I'])][j]+=rec[f]/sb
    for i,rec in raw['switched_shunts'].items():
        if rec['STAT']==1:
            for n,b in zip(rec['N'],rec['B']):
                val=n*b/sb
                if val==0:break
                shunt[i][0]+=min(0,val);shunt[i][1]+=max(0,val)
    dispatch_cost=0.
    for g,entry in w['cost'].items():
        samples=raw['cost']['cost_tables'][raw['cost']['dispatch_tables'][raw['cost']['dispatch'][g]['DSPTBL']]['CTBL']]
        ts=entry['weights'];assert len(ts)==samples['NPAIRS']
        for t in ts:le('cost_weight_nonnegative',0,t,g)
        eq('cost_simplex',math.fsum(ts),1,g)
        eq('cost_power_interpolation',math.fsum(x/sb*t for x,t in zip(samples['X'],ts)),w['base']['p'][g],g)
        eq('cost_value_interpolation',math.fsum(y*t for y,t in zip(samples['Y'],ts)),entry['c'],g)
        dispatch_cost+=entry['c']
    case_penalties={};quality=[];thermal=[]
    for k,state in [(None,w['base'])]+list(w['contingencies'].items()):
        tag='base' if k is None else k
        event=None if k is None else raw['contingencies'][k]
        sets={typ:[key for key in keys if not(event and event['type']==typ and event['equipment']==key)] for typ,keys in active.items()}
        if event:
            assert event['equipment'] in active[event['type']]
            rec=raw[{'line':'lines','transformer':'transformers','generator':'generators'}[event['type']]][event['equipment']]
            affected={raw['buses'][str(rec[field])]['AREA'] for field in (['I'] if event['type']=='generator' else ['I','J'])}
        for field in ['v','theta','b','bus_slacks']:assert set(state[field])==set(I)
        for field in ['p','q']:assert set(state[field])==set(raw['generators'])
        nodal={i:[0.,0.] for i in I};penalty=0.
        for i in I:
            bus=raw['buses'][i];lo,hi=('NVLO','NVHI') if k is None else ('EVLO','EVHI')
            bounds('voltage_domain',state['v'][i],bus[lo],bus[hi],tag+':'+i)
            bounds('continuous_shunt_domain',state['b'][i],*shunt[i],tag+':'+i)
            finite(state['theta'][i])
        if k is None:eq('base_reference_angle',state['theta'][str(data['system']['reference_bus'])],0,tag)
        for g,rec in raw['generators'].items():
            for v,low,high in [('p','PB','PT'),('q','QB','QT')]:
                if g in sets['generator']:bounds('generator_domain',state[v][g],rec[low]/sb,rec[high]/sb,tag+':'+g+v)
                else:eq('inactive_generator_zero',state[v][g],0,tag+':'+g+v)
            if k is not None and g in sets['generator']:
                i=str(rec['I'])
                residuals=[('reactive_response',state['q'][g],rec['QB']/sb,rec['QT']/sb,w['base']['v'][i]-state['v'][i])]
                if raw['buses'][i]['AREA'] in affected:
                    residuals.append(('active_response',state['p'][g],rec['PB']/sb,rec['PT']/sb,w['base']['p'][g]+raw['inl'][g]['R']*finite(state['Delta'])-state['p'][g]))
                else:eq('nonparticipating_response',state['p'][g],w['base']['p'][g],tag+':'+g)
                for name,x,lo,hi,r in residuals:
                    # Check the two ORIGINAL signed disjuncts, not the solver's products.
                    left=max(0.,lo-x,r,abs((x-lo)*r))
                    right=max(0.,x-hi,-r,abs((x-hi)*r))
                    record(name,min(left,right),tag+':'+g)
        for typ,family in [('line','lines'),('transformer','transformers')]:
            assert set(state['flow'][typ])==set(sets[typ])
            assert set(state['branch_slacks'][typ])==set(active[typ])
            for key in active[typ]:
                entry=state['branch_slacks'][typ][key]
                branch_cost=segments(entry,tag+':'+typ+':'+key)
                if key not in sets[typ]:continue
                penalty+=branch_cost;rec=raw[family][key]
                o,d=str(rec['I']),str(rec['J']);vo,vd=state['v'][o],state['v'][d]
                Uo=cmath.rect(vo,state['theta'][o]);Ud=cmath.rect(vd,state['theta'][d])
                if typ=='line':
                    y=1/complex(rec['R'],rec['X']);charge=complex(0,rec['B']/2)
                    Io=(y+charge)*Uo-y*Ud;Id=(y+charge)*Ud-y*Uo
                    rating=rec['RATEA' if k is None else 'RATEC']/sb
                else:
                    y=1/complex(rec['R12'],rec['X12']);ym=complex(rec['MAG1'],rec['MAG2'])
                    tau=rec['WINDV1']/rec['WINDV2'];a=cmath.rect(tau,rec['ANG1']*math.pi/180)
                    Io=(y/(tau*tau)+ym)*Uo-y/a.conjugate()*Ud
                    Id=y*Ud-y/a*Uo
                    rating=rec['RATA1' if k is None else 'RATC1']/sb
                So,Sd=Uo*Io.conjugate(),Ud*Id.conjugate()
                fl=state['flow'][typ][key]
                assert set(fl)=={'po','qo','pd','qd'}
                for end,value,bus in [('o',So,o),('d',Sd,d)]:
                    eq('original_AC_'+typ+'_flow',fl['p'+end],value.real,tag+':'+key+end+'p')
                    eq('original_AC_'+typ+'_flow',fl['q'+end],value.imag,tag+':'+key+end+'q')
                    nodal[bus][0]+=fl['p'+end];nodal[bus][1]+=fl['q'+end]
                    bound=rating*(state['v'][bus] if typ=='line' else 1.)
                    rhs=bound+entry['aggregate']
                    le('rating_RHS_nonnegative',0,rhs,tag+':'+key+end)
                    le('original_squared_'+typ+'_rating',fl['p'+end]**2+fl['q'+end]**2,rhs*rhs,tag+':'+key+end)
                    thermal.append({'case':tag,'type':typ,'equipment':key,'end':end,'utilization':abs(value)/bound if bound>0 else None})
        max_bus_slack=0.;total_bus_slack=0.
        for i in I:
            assert set(state['bus_slacks'][i])=={'P+','P-','Q+','Q-'}
            for entry in state['bus_slacks'][i].values():
                penalty+=segments(entry,tag+':'+i)
                max_bus_slack=max(max_bus_slack,entry['aggregate']);total_bus_slack+=entry['aggregate']
            gens=[g for g in sets['generator'] if str(raw['generators'][g]['I'])==i]
            rp=math.fsum(state['p'][g] for g in gens)-load[i][0]-fixed[i][0]*state['v'][i]**2-nodal[i][0]
            rq=math.fsum(state['q'][g] for g in gens)-load[i][1]+(fixed[i][1]+state['b'][i])*state['v'][i]**2-nodal[i][1]
            for name,value in [('P',rp),('Q',rq)]:eq('original_bus_balance_'+name,value,state['bus_slacks'][i][name+'+']['aggregate']-state['bus_slacks'][i][name+'-']['aggregate'],tag+':'+i)
        eq('case_penalty',state['c_sigma'],penalty,tag);case_penalties[tag]=penalty
        quality.append({'case':tag,'active_generation_pu':math.fsum(state['p'].values()),'fixed_active_load_pu':math.fsum(x[0] for x in load.values()),'maximum_bus_slack_pu':max_bus_slack,'total_bus_slack_pu':total_bus_slack,'penalty':penalty,'AGC_scale':state['Delta'],'generation_response_pu':math.fsum(abs(state['p'][g]-w['base']['p'][g]) for g in sets['generator']) if k else 0.})
    expected=dispatch_cost+.5*case_penalties['base']+.5/len(K)*math.fsum(case_penalties[k] for k in K)
    eq('original_objective',w['objective'],expected,'joint')
    peak_by_branch={}
    for x in thermal:
        key=(x['type'],x['equipment'],'normal' if x['case']=='base' else 'emergency')
        if x['utilization'] is not None:peak_by_branch[key]=max(peak_by_branch.get(key,0),x['utilization'])
    total_load=math.fsum(x[0] for x in load.values())
    quality_pass=(total_load>0 and max(q['total_bus_slack_pu'] for q in quality)<1e-8 and
                  max(case_penalties.values())<1e-3 and
                  all(q['active_generation_pu']>=total_load-1e-8 for q in quality) and
                  all(.70<=util<=.95000001 for util in peak_by_branch.values()) and
                  all(q['generation_response_pu']>.01 for q in quality if q['case']!='base' and raw['contingencies'][q['case']]['type']=='generator'))
    return {'instance_id':data['metadata']['instance_id'],'passed':not failures,'quality_passed':quality_pass,
            'absolute_row_tolerance':tolerance,'families':metrics,'failures':failures,'original_objective':expected,
            'per_case_quality':quality,'peak_thermal_utilization':[{'type':k[0],'equipment':k[1],'scope':k[2],'value':v} for k,v in peak_by_branch.items()],
            'no_generator_or_solver_import':True,'no_api_no_optimize':True,'scope':'All original physical rows, domains, cost/slack identities, original signed response alternatives and objective; all supplied K retained.'}


def witness_from_native_result(data,result,nonzero_projection=None):
    """Project labelled native variables back to every original paper quantity."""
    raw=data['raw'];values=result['variables']
    sparse=result.get('decision_encoding')=='original_ac_values_default_zero_v1'
    supplied=set(values) if sparse else None
    def value(label):
        name=json.dumps(label,separators=(',',':'),ensure_ascii=True)
        if sparse:
            supplied.discard(name);x=values.get(name,0.)
        else:x=values[name]
        if nonzero_projection is not None and x!=0:nonzero_projection[name]=x
        return x
    active={typ:[key for key,r in raw[family].items() if r[flag]==1] for typ,family,flag in [('line','lines','ST'),('transformer','transformers','STAT'),('generator','generators','STAT')]}
    result_w={'base':None,'contingencies':{},'cost':{},'objective':result['objective_value']}
    for k in [None]+list(raw['contingencies']):
        label=['base'] if k is None else ['contingency',k]
        event=raw['contingencies'].get(k)
        st={'v':{},'theta':{},'b':{},'p':{},'q':{},'flow':{'line':{},'transformer':{}},'branch_slacks':{'line':{},'transformer':{}},'bus_slacks':{},'Delta':0. if k is None else value(label+['Delta']),'c_sigma':value(label+['c_sigma'])}
        for i in raw['buses']:
            for target,source in [('v','v'),('theta','theta'),('b','b_CS')]:st[target][i]=value(label+[source,i])
            st['bus_slacks'][i]={}
            for kind in ('P+','P-','Q+','Q-'):
                name='sigma_bus_'+kind
                st['bus_slacks'][i][kind]={'aggregate':value(label+[name,i]),'segments':[value(label+[name+'_segment',i,n]) for n in (1,2,3)]}
        for g in raw['generators']:
            for kind in ('p','q'):st[kind][g]=value(label+[kind,g])
        for typ in ('line','transformer'):
            for key in active[typ]:
                name='sigma_'+typ+'_S'
                st['branch_slacks'][typ][key]={'aggregate':value(label+[name,key]),'segments':[value(label+[name+'_segment',key,n]) for n in (1,2,3)]}
                if not(event and event['type']==typ and event['equipment']==key):
                    st['flow'][typ][key]={kind:value(label+[typ+'_'+kind,key]) for kind in ('po','qo','pd','qd')}
        if k is None:result_w['base']=st
        else:result_w['contingencies'][k]=st
    for g in active['generator']:
        samples=raw['cost']['cost_tables'][raw['cost']['dispatch_tables'][raw['cost']['dispatch'][g]['DSPTBL']]['CTBL']]
        result_w['cost'][g]={'c':value(['base','c',g]),'weights':[value(['base','t',g,h]) for h in range(1,samples['NPAIRS']+1)]}
    if supplied:raise ValueError('Unknown original AC decision: '+next(iter(supplied)))
    return result_w

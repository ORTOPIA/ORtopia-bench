"""Independent original-equation replay, including recursive expected cost."""
import argparse, json, math
from pathlib import Path
from paper06_equations import check_rows

def compact(x):return json.dumps(x,separators=(',',':'),ensure_ascii=True)

def check(data, values=None, objective=None, tolerance=1e-6):
    values=values if values is not None else data['feasible_witness']
    def v(f,h,i,t=None):
        key=[h,i] if f=='u' else [h,i,t]
        value=values[f][compact(key)]
        if type(value) not in (int,float) or not math.isfinite(value):raise ValueError('Nonfinite witness coordinate')
        return value
    S=data['index_sets'];N,G,B=S['N'],S['G'],S['B'];T=data['T'];gb=data['generation_bounds'];bat=data['battery']
    gbus={g:i for i,gs in S['G_i'].items() for g in gs};bbus={b:i for i,bs in S['B_i'].items() for b in bs}
    d={'T':T,'tau':data['recovery_duration'],'wait':{t+1:p for t,p in enumerate(data['probabilities']['waiting'])},
       'events':{o:{'prob':data['probabilities']['scenario'][o],'failure':(c['type'],c['id'])} for o,c in S['scenario_components'].items()},
       'M':data['M'],'penalty':data['costs']['mismatch'],'dt':{t+1:x for t,x in enumerate(data['period_duration'])},
       'bus':{i:{'v':(data['voltage_bounds']['lower'][i],data['voltage_bounds']['upper'][i]),
          'demand':{t:(data['demand']['dp'][j][t-1],data['demand']['dq'][j][t-1]) for t in range(1,T+1)}} for j,i in enumerate(N)},
       'generator':{g:{'bus':gbus[g],'pmin':gb['sp_lower'][g],'pmax':gb['sp_upper'][g],
          'qmin':gb['sq_lower'][g],'qmax':gb['sq_upper'][g],'rdown':data['ramp_bounds']['down'][g],
          'rup':data['ramp_bounds']['up'][g],'c1':data['costs']['linear'][g],'c2':data['costs']['quadratic'][g]} for g in G},
       'battery':{b:{'bus':bbus[b],'u_max':bat['apparent_power'][b],'u_cost':data['costs']['investment'][b],
          'energy_max':bat['energy'][b],'initial':bat['initial_inventory'][b],
          'pieces':[(p['alpha'],p['beta']) for p in data['efficiency_pieces'][b]]} for b in B},
       'line':{compact(e):{'ends':e,'r':data['line_data']['R'][compact(e)],'x':data['line_data']['X'][compact(e)],
          'rate':data['line_data']['W'][compact(e)]} for e in S['E']}}
    witness={'u':{b:v('u',0,b) for b in B},'nodes':{}}
    if objective is not None:witness['objective']=objective
    root_initial={b:abs(v('w',0,b,0)-bat['initial_inventory'][b]) for b in B}
    expected_coordinates=0
    for node in data['history_tree']:
        h,start,parent=node['id'],node['start'],node['parent_id']
        w={'parent':parent,'start':start,'event':node['observed_scenario'],'states':{}}
        expected_coordinates+=2*len(B)
        if h:
            w.update(entering_p={g:v('sp',h,g,start-1) for g in G},entering_w={b:v('w',h,b,start-1) for b in B},u={b:v('u',h,b) for b in B})
            expected_coordinates+=len(G)
        for t in range(start,T+1):
            w['states'][t]={'gen':{g:(v('sp',h,g,t),v('sq',h,g,t)) for g in G},
              'bat':{b:tuple(v(f,h,b,t) for f in ('w','y','zp','zq')) for b in B},
              'flow':{e:(v('P',h,e,t),v('Q',h,e,t)) for e in d['line']},
              'voltage':{i:v('V',h,i,t) for i in N},
              'mismatch':{i:tuple(v(f,h,i,t) for f in ('Lp_plus','Lp_minus','Lq_plus','Lq_minus')) for i in N}}
            expected_coordinates+=2*len(G)+4*len(B)+2*len(d['line'])+5*len(N)
        witness['nodes'][h]=w
    actual=sum(len(x) for x in values.values())
    if expected_coordinates!=actual:raise ValueError(f'Coordinate coverage mismatch {actual} vs {expected_coordinates}')
    rows,total=check_rows(d,witness,tolerance,return_objective=True)
    maxima={f:max([0.]+[v[0] for v in rs.values()]) for f,rs in rows.items()}
    maxima['root_initial_inventory']=max(root_initial.values(),default=0.)
    return {'passed':all(x<=tolerance for x in maxima.values()),'absolute_tolerance':tolerance,'objective_recomputed':total,
      'max_violations':maxima,'row_counts':{f:len(rs) for f,rs in rows.items()},'variables_checked':actual,
      'recursive_cost_and_occupancy_checked':True}

def main():
    p=argparse.ArgumentParser();p.add_argument('--instance');p.add_argument('--all-dir');p.add_argument('--output',required=True);a=p.parse_args()
    files=sorted(Path(a.all_dir).glob('*.json')) if a.all_dir else [Path(a.instance)]
    records=[]
    for f in files:
        d=json.loads(f.read_text(encoding='utf8'));r=check(d,objective=d['metadata']['generation_validation']['witness_objective'])
        records.append({'instance':f.stem,**r})
    out={'passed':all(r['passed'] for r in records),'instances':records}
    Path(a.output).write_text(json.dumps(out,ensure_ascii=False,indent=2),encoding='utf8')
    return 0 if out['passed'] else 1
if __name__=='__main__':raise SystemExit(main())

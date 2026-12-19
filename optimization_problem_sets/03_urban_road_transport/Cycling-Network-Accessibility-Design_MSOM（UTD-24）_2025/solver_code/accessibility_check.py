"""Evaluate the accessibility design equations on a complete canonical point."""
import json
import math
import numpy as np
from scipy.sparse import csr_matrix


def label(value):
    return json.dumps(value, ensure_ascii=False, separators=(',', ':'))


def check_canonical(data, candidate, tolerance=1e-5):
    sets = data['sets']
    edges, upgrade, nodes, ods = ([label(k) for k in sets[field]] for field in ['E', 'E_h', 'N_h', 'S'])
    ei = {edge:i for i,edge in enumerate(edges)}
    ui = {edge:i for i,edge in enumerate(upgrade)}
    values = candidate['variables']
    def ordered(row, keys):
        if set(row) != set(keys):
            raise ValueError('Candidate coordinates differ from instance index set')
        vector = np.asarray([row[k] for k in keys], dtype=float)
        if not np.all(np.isfinite(vector)):
            raise ValueError('Nonfinite decision')
        return vector
    try:
        x = ordered(values['x'], upgrade)
        z = ordered(values['z'], nodes)
        v = ordered(values['v'], ods)
        if set(values['y']) != set(ods):
            raise ValueError('Missing or extra OD rows')
        y = np.vstack([ordered(values['y'][key], edges) for key in ods])
        travel = y @ np.asarray([data['t'][e] for e in edges])
        flow = csr_matrix(data['A']) @ y.T
        residual = np.asarray([data['e'][od] for od in ods]).T - flow
        worst = max(0., np.max(abs(residual)), np.max(-y), np.max(y-1), np.max(-v),
                    np.max(-x), np.max(x-1), np.max(abs(x-np.rint(x))),
                    np.max(-z), np.max(z-1), np.max(abs(z-np.rint(z))),
                    x @ [data['c'][e] for e in upgrade] - data['B_edge'],
                    z @ [data['b'][n] for n in sets['N_h']] - data['B_node'],
                    np.max(y[:,[ei[e] for e in upgrade]]-x),
                    np.max(v+data['beta_1']*travel-1),
                    np.max(v+data['beta_2']*travel-1-(data['beta_2']-data['beta_1'])*data['T_1']))
        incidence_rows = 0
        for i,n in enumerate(sets['N_h']):
            incoming = [label(e) for e in sets['E_h_minus'][n]]
            incident = set(incoming+[label(e) for e in sets['E_h_plus'][n]])
            for edge in incoming:
                for other in incident:
                    worst = max(worst,np.max(y[:,ei[edge]]-x[ui[other]]-z[i]))
                    incidence_rows += 1
        q=np.asarray([data['q'][od] for od in ods])
        objective=float(q@v)
        if candidate.get('objective_value') is not None:
            given=float(candidate['objective_value'])
            if not math.isfinite(given):raise ValueError('Nonfinite objective')
            worst=max(worst,abs(given-objective))
        return dict(passed=bool(worst<=tolerance),max_violation=float(worst),objective_recomputed=objective,
                    variables_checked=len(x)+len(z)+len(v)+y.size,
                    constraints_checked=2+len(ods)*(len(sets['R'])+len(upgrade)+2+incidence_rows))
    except (KeyError,TypeError,ValueError,IndexError) as exc:
        return dict(passed=False,error=str(exc))


def check_submission(data,candidate,ctx):
    sets=data['sets'];edges,upgrades,nodes,ods=([label(e) for e in sets[key]] for key in ['E','E_h','N_h','S'])
    def coordinates():
        for e in upgrades:yield 'x_'+e
        for n in nodes:yield 'z_'+n
        for od in ods:
            for e in edges:yield 'y_'+od+'_'+e
        for od in ods:yield 'v_'+od
    supplied=next((k for k in ('decision_values','primal_values','variable_values','variables') if k in candidate),'variables');values=candidate[supplied]
    if supplied=='variables' and isinstance(values,dict) and set(values)=={'x','z','y','v'}:
        result=check_canonical(data,candidate)
        if result['passed'] and ctx['export_values']:
            items=(v for row in ([values['x'][e] for e in upgrades],[values['z'][n] for n in nodes],*([values['y'][od][e] for e in edges] for od in ods),[values['v'][od] for od in ods]) for v in row)
            ctx['exported_values']=dict(zip(coordinates(),items,strict=True))
        return result
    names=list(coordinates())
    if isinstance(values,dict) and len(values)==len(names) and not ctx['name_map'].get('variables') and all(k in values for k in names):aligned=values
    else:
        from field_alignment import align_variable_values
        aligned=align_variable_values(ctx,names,values,supplied)
    indexed=iter((aligned[k] for k in names) if isinstance(aligned,dict) else aligned);point=dict(x={e:next(indexed) for e in upgrades},z={n:next(indexed) for n in nodes},y={od:{e:next(indexed) for e in edges} for od in ods},v={od:next(indexed) for od in ods})
    if supplied!='variables' and 'variables' in candidate and point!=candidate['variables']:return dict(passed=False,error='Conflicting accessibility decision forms')
    result=check_canonical(data,dict(candidate,variables=point))
    if result['passed'] and ctx['export_values']:ctx['exported_values']=aligned if isinstance(aligned,dict) else dict(zip(names,aligned,strict=True))
    return result

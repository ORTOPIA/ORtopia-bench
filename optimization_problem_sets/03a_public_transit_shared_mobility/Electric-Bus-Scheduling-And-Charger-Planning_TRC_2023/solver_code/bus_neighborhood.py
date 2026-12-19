import time
import gurobipy as gp
import numpy as np
from scipy import sparse
import bus_tariff as grid

def projected_archive(data, archive, static):
    trips, stations = (data['model_data'][k] for k in ('T', 'C'))
    totals, energy, starts, occupied = grid.source_data(data, archive)
    coordinate = dict(archive['variables'])
    for i, trip in enumerate(trips):
        for j, station in enumerate(stations):
            coordinate[f'G[{trip},1,{station}]'] = totals[i,j]
    for j, station in enumerate(stations):
        name = f'A[{station}]'
        coordinate[name] = max(coordinate[name], occupied[:,j].sum(axis=0).max())
    return coordinate, (energy, starts, occupied)

def global_bound(data, static, incumbent, limit):
    """Every original integral solution projects into this MIP, with weakly lower objective."""
    d = data['model_data']
    with static.copy() as m:
        m.Params.OutputFlag = 0
        m.Params.TimeLimit = limit
        m.Params.Threads = 1
        original = {v.VarName: v for v in m.getVars()}
        for v in original.values():
            v.Start = incumbent[v.VarName]
        for trip in d['T']:
            station_choices = []
            for c in d['C']:
                y = original[f'Y[{trip},{c}]']
                tau = original[f'tau[{trip},{c}]']
                g = original[f'G[{trip},1,{c}]']
                station_choices.append(y)
                physical_start = d['b'][trip]+d['d'][trip]+d['t_end'][trip][c]+d['lambda']
                allowed = [n for n in d['N'] if d['q_next'][str(n)] >= physical_start]
                if allowed:
                    g.Obj += min(d['p'][str(n)][c] for n in allowed)
                else:
                    y.UB = 0
                m.addConstr(tau <= (1440.-min(physical_start,1440.))*y)
            m.addConstr(gp.quicksum(station_choices) <= 1)
        m.optimize()
        return dict(kind='all routes, hourly minimum admissible site tariff and relaxed shared charging times',
                    variables=m.NumVars, constraints=m.NumConstrs, native_status=m.Status,
                    native_seconds=m.Runtime, global_lower_bound=m.ObjBound)

def fixed_duties(data, archive, static, incumbent, limit, native_grid=False):
    """Optimize slot selection simultaneously for the 24 real charging stops in the fixed vehicle duties."""
    d = data['model_data']
    trips, stations, periods = (d[k] for k in ('T','C','N'))
    q = np.array([d['q'][str(n)] for n in periods])
    qnext = np.array([d['q_next'][str(n)] for n in periods])
    with static.copy() as m:
        m.Params.OutputFlag = 0
        m.Params.FeasibilityTol = 1.e-8
        m.Params.IntFeasTol = 1.e-8
        m.Params.TimeLimit = limit
        m.Params.Threads = 1
        original = {v.VarName:v for v in m.getVars()}
        for name,v in original.items():
            v.Start = incumbent[name]
            if name.startswith(('X[','Y[','G[')):
                v.LB = v.UB = incumbent[name]
        active = [r for r in archive['trip_schedule'] if r['charging_after']]
        options = []
        selected_archive = []
        option_rows = []
        for row in active:
            trip = row['trip_id']
            c, archived_start, archived_end, amount = row['charging_after']
            i, j = trips.index(trip), stations.index(c)
            duration = amount / d['sigma'][row['bus_type']]
            earliest = d['b'][trip]+d['d'][trip]+d['t_end'][trip][c]+d['lambda']
            latest = 1440.-duration
            if row['successor'] in trips:
                successor = row['successor']
                latest = min(latest, d['b'][successor]-d['t_start'][successor][c]-duration)
            candidate = {float(earliest),float(archived_start)}
            candidate.update(map(float,q[(q>=earliest) & (q<=latest)]))
            indices = []
            for start in sorted(candidate):
                if start < earliest-1.e-7 or start > latest+1.e-7:
                    continue
                slot = min(len(q)-1,int(np.searchsorted(q,start,side='right'))-1)
                finish = start+duration
                end = int(np.searchsorted(q,finish-1.e-7,side='left'))
                assert slot >= 0 and start <= qnext[slot]+1.e-7 and end<=len(q)
                indices.append(len(options))
                selected_archive.append(abs(start-archived_start)<1.e-8)
                options.append((i,j,start,slot,end,amount,amount*d['p'][str(periods[slot])][c]))
            assert indices and sum(selected_archive[k] for k in indices)==1
            option_rows.append((trip,c,indices,earliest))
        choice = m.addMVar(len(options),vtype='B',obj=(0 if native_grid else np.array([o[-1] for o in options])))
        choice.Start = np.array(selected_archive, dtype=float)
        for trip,c,indices,earliest in option_rows:
            m.addConstr(choice[indices].sum()==1)
            m.addConstr(np.array([options[k][2]-earliest for k in indices])@choice[indices]==original[f'tau[{trip},{c}]'])
        for trip in trips:
            for c in stations:
                if incumbent[f'Y[{trip},{c}]'] < .5:
                    original[f'tau[{trip},{c}]'].UB = 0.
        row_ids = []
        col_ids = []
        for k,(i,j,start,z,end,amount,_) in enumerate(options):
            row_ids.extend(j*len(q)+n for n in range(z,end))
            col_ids.extend([k]*(end-z))
        mat = sparse.csr_matrix((np.ones(len(row_ids)),(row_ids,col_ids)),shape=(len(stations)*len(q),len(options)))
        cap = gp.MVar.fromlist([original[f'A[{c}]'] for c in stations for n in periods])
        active_grid_columns = None
        if native_grid:
            # Under fixed route/station/charge amounts these exact mappings define the
            # three original source families for each candidate start. One original slot
            # can be reached by several continuous start alternatives.
            cells = len(trips)*len(stations)*len(q)
            selected_starts = np.array([(i*len(stations)+j)*len(q)+z for i,j,_,z,_,_,_ in options])
            occupied_cells = np.array([(i*len(stations)+j)*len(q)+n for i,j,_,z,end,_,_ in options for n in range(z,end)],dtype='int32')
            w_index, w_inverse = np.unique(selected_starts,return_inverse=True)
            v_index, v_inverse = np.unique(occupied_cells,return_inverse=True)
            bounds = np.zeros((3,cells))
            bounds[0,w_index] = 1.
            bounds[1,w_index] = d['D_max']
            bounds[2,v_index] = 1.
            vartype = np.array(['B','C','B'])[:,None]
            price_matrix = np.array([[d['p'][str(n)][c] for n in periods] for c in stations])
            obj = np.zeros((3,cells))
            obj[1,w_index] = price_matrix[(w_index//len(q))%len(stations),w_index%len(q)]
            fine = m.addMVar((3,cells),ub=bounds,vtype=np.broadcast_to(vartype,(3,cells)),obj=obj,name='W_G_V')
            del obj,bounds
            column = np.arange(len(options))
            matrices = [
                sparse.csr_matrix((np.ones(len(options)),(w_inverse,column)),shape=(len(w_index),len(options))),
                sparse.csr_matrix((np.array([o[5] for o in options]),(w_inverse,column)),shape=(len(w_index),len(options))),
                sparse.csr_matrix((np.ones(len(col_ids)),(v_inverse,col_ids)),shape=(len(v_index),len(options))),
            ]
            for family,indices,matrix in zip(range(3),(w_index,w_index,v_index),matrices):
                m.addConstr(fine[family,indices]==matrix@choice)
            station_slots = v_index % (len(stations)*len(q))
            capacity_matrix = sparse.csr_matrix((np.ones(len(v_index)),(station_slots,np.arange(len(v_index)))),
                                                 shape=(len(stations)*len(q),len(v_index)))
            m.addConstr(capacity_matrix@fine[2,v_index] <= cap)
            active_grid_columns = 2*len(w_index)+len(v_index)
        else:
            m.addConstr(mat@choice <= cap)
        m.optimize()
        if not m.SolCount:
            raise ValueError('No optimized conditional fleet assignment')
        values = {k:v.X for k,v in original.items() if not k.startswith('G[')}
        if native_grid:
            lookup = fine.X.reshape(3,len(trips),len(stations),len(q))
            energy,starts,occupied = lookup[1],lookup[0],lookup[2]
        else:
            energy,starts,occupied = (np.zeros((len(trips),len(stations),len(periods)),dtype=t) for t in (float,'int8','int8'))
            for k in np.flatnonzero(choice.X>.5):
                i,j,start,z,end,amount,_ = options[k]
                energy[i,j,z] = amount
                starts[i,j,z] = 1
                occupied[i,j,z:end] = 1
        audit = grid.source_residuals(d,values,(energy,starts,occupied),static)
        assert audit['passed'] and abs(m.ObjVal-audit['objective_recomputed'])<1.e-5, audit
        return dict(kind='fixed vehicle links and charging amounts, full joint selection of admissible fine-grid starts and shared plugs',
                    active_charges=len(active), start_choices=len(options), native_status=m.Status,
                    variables=m.NumVars,constraints=m.NumConstrs, native_seconds=m.Runtime,
                    native_grid=native_grid,free_timing_coordinates_after_fleet_restriction=active_grid_columns,
                    source_replay=audit,feasible_objective=m.ObjVal), values, (energy,starts,occupied)

def solve(data,archive,core,time_limit):
    """Find a checked incumbent and an independent global lower bound for the full bus model."""
    deadline = time.monotonic()+time_limit
    d = data['model_data']
    trips, stations, periods = (d[k] for k in ('T','C','N'))
    with grid.static_model(data,core) as static:
        coordinate, arrays = projected_archive(data,archive,static)
        warm = grid.source_residuals(d,coordinate,arrays,static)
        if not warm['passed']:
            raise ValueError(warm)
        del arrays
        lower = global_bound(data,static,coordinate,max(.01,min(15.,(deadline-time.monotonic())*.25)))
        upper,values,arrays = fixed_duties(data,archive,static,coordinate,max(.01,deadline-time.monotonic()-2),True)
        objective = upper['feasible_objective']
        bound = lower['global_lower_bound']
        if not np.isfinite(bound) or not bound <= objective+1.e-5 <= warm['objective_recomputed']+1.e-4:
            raise ValueError('Invalid global fleet bound or charging-plan improvement')
        for tag,array in zip(('G','W','V'),arrays):
            for i,trip in enumerate(trips):
                for j,station in enumerate(stations):
                    for k,n in enumerate(periods):
                        v = array[i,j,k]
                        values[f'{tag}[{trip},{n},{station}]'] = float(v) if tag=='G' else int(round(v))
        duration = np.array([d['q_next'][str(n)] for n in periods])
        bases = np.array([d['b'][i]+d['d'][i]+d['t_end'][i][c]+d['lambda'] for i in trips for c in stations])
        later_pairs = int(np.sum((duration[None,:]>=bases[:,None])*(len(periods)-np.arange(len(periods)))[None,:]))
        pairs = len(trips)*len(stations)
        rows = (static.NumConstrs+3*pairs+len(trips)*len(periods)+len(trips)+pairs*len(periods)
                +len(stations)*len(periods)+len(d['K'])*later_pairs)
        source = dict(variables=len(values),constraints=rows)
        native = {key:upper[key] for key in ('variables','constraints')}
        return dict(status='feasible_not_proven_optimal',objective_value=objective,bound=bound,
                    certified_relative_gap=(objective-bound)/max(abs(objective),1.e-12),
                    native_status=upper['native_status'],native_seconds=upper['native_seconds']+lower['native_seconds'],
                    decision_values=values,validation=upper['source_replay'],solver_metadata={
                        'actual_counts':native,'original_variables':len(values),'source_model':source,
                        'model_scope':'Native full-coordinate charging subproblem conditional on archived vehicle routes, charging stations, and positive charge amounts. Shared plugs, admissible starts, waits, empty-running times, operating costs and infrastructure choices are jointly optimized. The separate unrestricted fleet relaxation provides the global bound.',
                        'conditional_charging':upper,'unrestricted_route_lower_bound':lower,
                        'coarse_reference_objective':warm['objective_recomputed']})

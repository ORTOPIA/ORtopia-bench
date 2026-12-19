#!/usr/bin/env python3

"""solver.py: exact binary set-partitioning formulation (2)."""

import argparse

import json

import math

import time

import traceback

import gurobipy as gp

from gurobipy import GRB

from constraint_validation import checked_optimize

from selected_model_check import check_partition





def require(condition, message):

    if not condition:

        raise ValueError(message)





def main():

    parser = argparse.ArgumentParser()

    parser.add_argument('--instance', required=True)

    parser.add_argument('--output', required=True)

    parser.add_argument('--time-limit', required=True, type=float)

    parser.add_argument('--validate-only', action='store_true')

    args = parser.parse_args()

    start = time.monotonic()

    deadline = start + args.time_limit

    result = dict(instance_id=None, status='ERROR', objective_value=None,

                  variables={}, runtime_seconds=None, mip_gap=None,

                  solver_metadata={'raw_status': None, 'status_rechecks': [],

                                   'diagnostics_skipped': []}, error=None)

    meta = result['solver_metadata']

    model = None

    env = None



    def remaining():

        return max(0.0, deadline - time.monotonic() - 0.15)



    def check_budget():

        if remaining() <= 0:

            raise TimeoutError('Total execution budget exhausted during validation or construction.')



    def status_name(code):

        for name in ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',

                     'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',

                     'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',

                     'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT'):

            if getattr(GRB, name, None) == code:

                return name

        return 'STATUS_' + str(code)



    def identifier(x):

        require(isinstance(x, (str, int)) and not isinstance(x, bool),

                'Vertex identifiers must be strings or integers.')

        return (type(x).__name__, x)



    def finite_attr(attr):

        try:

            value = model.getAttr(attr)

            if isinstance(value, (int, float)) and math.isfinite(value):

                return value

        except (gp.GurobiError, AttributeError):

            pass

        return None



    try:

        require(math.isfinite(args.time_limit) and args.time_limit > 0,

                '--time-limit must be positive and finite.')

        with open(args.instance, encoding='utf-8') as stream:

            data = json.load(stream)

        require(isinstance(data, dict), 'Input must be a JSON object.')
        if isinstance(data.get('G'),dict) and 'path_order' in data['G']:
            from path_partition import solve_path
            result = solve_path(data, args.time_limit, args.validate_only)
            return

        for field in ('G', 's', 'admissible_clubs', 'incidence'):

            require(field in data, 'Missing required mathematical input: ' + field)

        md = data.get('metadata', {})

        require(isinstance(md, dict), 'metadata must be an object when supplied.')

        result['instance_id'] = md.get('instance_id')

        graph = data['G']

        require(isinstance(graph, dict), 'G must be an object.')

        for field in ('vertices', 'edges'):

            require(field in graph, 'Missing required field: G.' + field)

            require(isinstance(graph[field], list), 'G.' + field + ' must be an array.')

        vertices = graph['vertices']

        keys = [identifier(v) for v in vertices]

        require(len(set(keys)) == len(keys), 'G.vertices contains duplicates.')

        positions = {v: i for i, v in enumerate(keys)}

        n = len(vertices)

        adjacency = [set() for _ in vertices]

        edges = set()

        for k, edge in enumerate(graph['edges']):

            check_budget()

            require(isinstance(edge, list) and len(edge) == 2, 'Invalid edge at index ' + str(k))

            a, b = (identifier(x) for x in edge)

            require(a in positions and b in positions and a != b,

                    'Edges must connect two distinct vertices in V.')

            i, j = positions[a], positions[b]

            pair = tuple(sorted((i, j)))

            require(pair not in edges, 'Duplicate undirected edge: ' + str(k))

            edges.add(pair)

            adjacency[i].add(j)

            adjacency[j].add(i)

        s = data['s']

        require(type(s) is int and s > 0, 's must be a positive integer (canonical domain).')

        clubs = data['admissible_clubs']

        require(isinstance(clubs, list), 'admissible_clubs must be an array.')

        subsets = []

        seen = set()

        for j, club in enumerate(clubs):

            check_budget()

            require(isinstance(club, list), 'Each admissible club must be an array.')

            ck = [identifier(v) for v in club]

            require(len(set(ck)) == len(ck), 'Repeated vertex in club ' + str(j))

            require(all(v in positions for v in ck), 'Club contains a vertex outside V.')

            subset = frozenset(positions[v] for v in ck)

            require(subset not in seen, 'Duplicate club at index ' + str(j))

            seen.add(subset)

            subsets.append(subset)

            # Check induced shortest-path diameter, not distances in the full graph.

            for source in subset:

                check_budget()

                reached = {source}

                frontier = {source}

                for _ in range(min(s, len(subset))):

                    frontier = {v for u in frontier for v in adjacency[u]

                                if v in subset and v not in reached}

                    reached.update(frontier)

                    if not frontier or reached == subset:

                        break

                require(reached == subset, 'Club ' + str(j) + ' has induced diameter greater than s.')

        # The selected model requires the COMPLETE graph-generated family.

        endpoints = [v for v in range(n) if len(adjacency[v]) == 1]
        path = []
        if n == 1:
            path = [0]
        elif len(endpoints) == 2 and all(1 <= len(adj) <= 2 for adj in adjacency):
            previous = None
            current = endpoints[0]
            while current is not None:
                path.append(current)
                following = next((v for v in adjacency[current] if v != previous), None)
                previous, current = current, following
        if len(path) == n:
            # In a path, an induced connected vertex set is an interval. Its
            # diameter is the interval length minus one. Admissibility and
            # uniqueness of every listed club were checked above.
            longest = min(n, s + 1)
            expected_count = longest * (2 * n - longest + 1) // 2
            require(len(seen) == expected_count, 'Incomplete admissible_clubs for path graph.')
        else:
            for mask in range(1, 1 << n):

                check_budget()

                subset = frozenset(i for i in range(n) if mask & (1 << i))

                if subset in seen:

                    continue

                admissible = True

                for source in subset:

                    reached, frontier = {source}, {source}

                    for _ in range(min(s, len(subset))):

                        frontier = {v for u in frontier for v in adjacency[u]

                                    if v in subset and v not in reached}

                        reached.update(frontier)

                        if not frontier or reached == subset:

                            break

                    if reached != subset:

                        admissible = False

                        break

                require(not admissible, 'Incomplete admissible_clubs; missing subset: ' +

                        str([vertices[i] for i in sorted(subset)]))

        meta['family_completeness_verified'] = True

        incidence = data['incidence']

        require(isinstance(incidence, list) and len(incidence) == n,

                'incidence must have |V| rows.')

        m = len(clubs)

        for i, row in enumerate(incidence):

            check_budget()

            require(isinstance(row, list) and len(row) == m,

                    'incidence row ' + str(i) + ' must have |S| entries.')

            for j, value in enumerate(row):

                require(type(value) in (int, float) and value in (0, 1),

                        'incidence entries must be binary numbers.')

                require(value == int(i in subsets[j]),

                        'Inconsistent incidence at row %d, column %d.' % (i, j))

        meta['formulation'] = 'Exact binary set-partitioning (2a)-(2c)'

        meta['family_interpretation'] = 'Complete graph-generated s-club family; path intervals or exhaustive induced-diameter verification.'

        meta['domain_choice'] = 'Canonical s > 0; benchmark-only restriction s in {2,3,4,5} is not imposed.'

        check_budget()

        env = gp.Env(empty=True)

        env.setParam('OutputFlag', 0)

        env.start()

        model = gp.Model('s_club_partition', env=env)

        model.Params.Threads = 2

        model.Params.TimeLimit = remaining()

        try:

            model.Params.InfUnbdInfo = 1

        except gp.GurobiError as exc:

            meta['inf_unbd_info_unavailable'] = str(exc)

        lam = model.addVars(m, vtype=GRB.BINARY, name='lambda')

        model.setObjective(gp.quicksum(lam[j] for j in range(m)), GRB.MINIMIZE)

        for i in range(n):

            check_budget()

            model.addConstr(gp.quicksum(lam[j] for j in range(m) if incidence[i][j] == 1)

                            == 1, name='exact_vertex_partition[%d]' % i)

        model.update()

        meta['coefficient_statistics'] = {}

        for attr in ('NumVars', 'NumConstrs', 'NumBinVars', 'NumNZs', 'MinCoeff',

                     'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff', 'MinRHS', 'MaxRHS',

                     'MinBound', 'MaxBound'):

            value = finite_attr(attr)

            if value is not None:

                meta['coefficient_statistics'][attr] = value

        meta['gurobi_version'] = list(gp.gurobi.version())

        warnings = []



        def callback(cbmodel, where):

            if where == GRB.Callback.MESSAGE:

                message = cbmodel.cbGet(GRB.Callback.MSG_STRING).strip()

                if any(word in message.lower() for word in ('warning', 'numerical', 'large matrix', 'ill-conditioned')):

                    warnings.append(message)



        if args.validate_only:

            result['status'] = 'VALIDATED'

            meta['raw_status'] = int(model.Status)

        else:

            model.Params.TimeLimit = remaining()

            checked_optimize(model,callback)

            if model.Status == GRB.INF_OR_UNBD:

                meta['initial_status'] = {'raw_status': int(model.Status), 'status': status_name(model.Status)}

                if remaining() > 0.2:

                    model.Params.DualReductions = 0

                    model.reset()

                    model.Params.TimeLimit = remaining()

                    checked_optimize(model,callback)

                    meta['status_rechecks'].append({

                        'parameter_changes': {'DualReductions': 0, 'TimeLimit': model.Params.TimeLimit},

                        'raw_status': int(model.Status), 'status': status_name(model.Status),

                        'incumbent_found': model.SolCount > 0})

                else:

                    meta['diagnostics_skipped'].append('INF_OR_UNBD recheck: budget exhausted')

            meta['raw_status'] = int(model.Status)

            result['status'] = status_name(model.Status)

            meta['sol_count'] = int(model.SolCount)

            if model.SolCount > 0:

                result['objective_value'] = finite_attr('ObjVal')

                result['variables'] = {'lambda': [lam[j].X for j in range(m)]}

                result['validation'] = check_partition(incidence, [1.0]*m, result['variables']['lambda'], model.ObjVal)

                result['coded_model_validation'] = model._full_constraint_validation

                require(result['validation']['passed'], 'Selected TeX partition/domain check failed')

                result['mip_gap'] = finite_attr('MIPGap')

                for attr, key in (('ConstrVio', 'constr_vio'), ('BoundVio', 'bound_vio'), ('IntVio', 'int_vio')):

                    value = finite_attr(attr)

                    if value is not None:

                        meta[key] = value

            if model.Status == GRB.INFEASIBLE:

                if remaining() > 0.5:

                    try:

                        model.Params.TimeLimit = remaining()

                        model.computeIIS()

                        meta['iis_constraint_names'] = [c.ConstrName for c in model.getConstrs() if c.IISConstr]

                        meta['iis_bound_names'] = [v.VarName for v in model.getVars() if v.IISLB or v.IISUB]

                        meta['iis_minimal'] = bool(model.IISMinimal)

                    except gp.GurobiError as exc:

                        meta['iis_error'] = str(exc)

                else:

                    meta['diagnostics_skipped'].append('IIS: insufficient remaining budget')

            meta['numerical_warnings'] = warnings

    except Exception as exc:

        result['status'] = 'ERROR'

        result['error'] = str(exc)

        meta['exception_type'] = type(exc).__name__

        meta['traceback'] = traceback.format_exc()

        if model is not None:

            try:

                meta['raw_status'] = int(model.Status)

            except (gp.GurobiError, AttributeError):

                pass

    finally:

        result['runtime_seconds'] = time.monotonic() - start

        with open(args.output, 'w', encoding='utf-8') as stream:

            json.dump(result, stream, indent=2, allow_nan=False)

            stream.write('\n')

        if model is not None:

            model.dispose()

        if env is not None:

            env.dispose()





if __name__ == '__main__':

    main()


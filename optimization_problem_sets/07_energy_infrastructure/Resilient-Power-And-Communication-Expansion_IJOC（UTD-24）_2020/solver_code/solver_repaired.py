#!/usr/bin/env python3
import argparse
import cmath
import json
import math
import os
import threading
import time

import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)


PHASES = ('a', 'b', 'c')
PHASE_EXP = {'a': 2, 'b': 1, 'c': 0}


def fail(message):
    raise ValueError(message)


def path_value(root, path):
    cur = root
    for part in path.split('.'):
        if not isinstance(cur, dict) or part not in cur:
            fail(f'Missing required field {path!r}')
        cur = cur[part]
    return cur


def has_path(root, path):
    cur = root
    for part in path.split('.'):
        if not isinstance(cur, dict) or part not in cur:
            return False
        cur = cur[part]
    return True


def id_token(value, path):
    if isinstance(value, bool) or not isinstance(value, (str, int)):
        fail(f'{path}: IDs must be strings or integers')
    return str(value)


def read_ids(root, path):
    values = path_value(root, path)
    if not isinstance(values, list):
        fail(f'{path}: expected an array')
    tokens = [id_token(v, path) for v in values]
    if len(set(tokens)) != len(tokens):
        fail(f'{path}: IDs must be unique')
    return values


def indexed_object(value, ids, path):
    if not isinstance(value, dict):
        fail(f'{path}: expected an object')
    tokens = [id_token(i, path) for i in ids]
    if len(set(tokens)) != len(tokens):
        fail(f'{path}: indexed IDs have colliding string representations')
    expected = set(tokens)
    actual = set(value)
    missing, extra = expected - actual, actual - expected
    if missing or extra:
        fail(f'{path}: keys must match the indexed set; missing={sorted(missing)}, extra={sorted(extra)}')
    return {entity: value[id_token(entity, path)] for entity in ids}


def finite_number(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(float(value)):
        fail(f'{path}: expected a finite real number')
    return float(value)


def close_number(actual, expected, path):
    value = finite_number(actual, path)
    if not math.isclose(value, float(expected), rel_tol=1e-10, abs_tol=1e-12):
        fail(f'{path}: value {value!r} does not agree with the derived value {expected!r}')


def phase_mapping(root, path, entities):
    outer = indexed_object(path_value(root, path), entities, path)
    result = {}
    for entity in entities:
        values = outer[entity]
        if not isinstance(values, list):
            fail(f'{path}[{entity!r}]: expected an array of phases')
        seen = set()
        phases = []
        for phase in values:
            if phase not in PHASES:
                fail(f'{path}[{entity!r}]: phase {phase!r} is not in {PHASES}')
            if phase in seen:
                fail(f'{path}[{entity!r}]: duplicate phase {phase!r}')
            seen.add(phase)
            phases.append(phase)
        result[entity] = phases
    return result


def scalar_map(root, path, entities):
    outer = indexed_object(path_value(root, path), entities, path)
    return {entity: finite_number(outer[entity], f'{path}[{entity!r}]') for entity in entities}


def entity_phase_map(root, path, entities, phase_map):
    outer = indexed_object(path_value(root, path), entities, path)
    result = {}
    for entity in entities:
        row = outer[entity]
        if not isinstance(row, dict):
            fail(f'{path}[{entity!r}]: expected a phase-indexed object')
        expected = set(phase_map[entity])
        if set(row) != expected:
            fail(f'{path}[{entity!r}]: phase keys must match {sorted(expected)}; got {sorted(row)}')
        for phase in phase_map[entity]:
            result[(entity, phase)] = finite_number(row[phase], f'{path}[{entity!r}][{phase!r}]')
    return result


def matrix_map(root, path, edges, phase_map):
    outer = indexed_object(path_value(root, path), edges, path)
    result = {}
    for edge in edges:
        phases = phase_map[edge]
        matrix = outer[edge]
        if isinstance(matrix, list):
            if len(matrix) != len(phases):
                fail(f'{path}[{edge!r}]: matrix row count must be {len(phases)}')
            for i, phase in enumerate(phases):
                row = matrix[i]
                if not isinstance(row, list) or len(row) != len(phases):
                    fail(f'{path}[{edge!r}]: each matrix row must have {len(phases)} entries')
                for j, phase2 in enumerate(phases):
                    result[(edge, phase, phase2)] = finite_number(row[j], f'{path}[{edge!r}][{i}][{j}]')
        elif isinstance(matrix, dict):
            if set(matrix) != set(phases):
                fail(f'{path}[{edge!r}]: matrix row keys must match {phases}')
            for phase in phases:
                row = matrix[phase]
                if not isinstance(row, dict) or set(row) != set(phases):
                    fail(f'{path}[{edge!r}][{phase!r}]: matrix column keys must match {phases}')
                for phase2 in phases:
                    result[(edge, phase, phase2)] = finite_number(row[phase2], f'{path}[{edge!r}][{phase!r}][{phase2!r}]')
        else:
            fail(f'{path}[{edge!r}]: expected a square matrix as arrays or nested objects')
    return result


def validate_members(values, allowed, path):
    tokens = {id_token(v, path) for v in allowed}
    for value in values:
        if id_token(value, path) not in tokens:
            fail(f'{path}: ID {value!r} is outside the permitted set')


def optional_complex(value, expected, path):
    if not isinstance(value, dict) or 're' not in value or 'im' not in value:
        fail(f'{path}: expected a complex object with numeric re and im fields')
    close_number(value['re'], expected.real, f'{path}.re')
    close_number(value['im'], expected.imag, f'{path}.im')


def optional_complex_matrices(root, path, edges, phase_map, expected):
    if not has_path(root, path):
        return
    outer = indexed_object(path_value(root, path), edges, path)
    for edge in edges:
        phases = phase_map[edge]
        rows = outer[edge]
        if not isinstance(rows, dict) or set(rows) != set(phases):
            fail(f'{path}[{edge!r}]: row keys must match {phases}')
        for phase in phases:
            row = rows[phase]
            if not isinstance(row, dict) or set(row) != set(phases):
                fail(f'{path}[{edge!r}][{phase!r}]: column keys must match {phases}')
            for phase2 in phases:
                optional_complex(row[phase2], expected[(edge, phase, phase2)], f'{path}[{edge!r}][{phase!r}][{phase2!r}]')


def validate_optional_derived(raw, d):
    if has_path(raw, 'derived') and not isinstance(raw['derived'], dict):
        fail('derived: expected an object')
    costs = ([d['cost_x'][e] for e in d['candidate_edges']] +
             [d['cost_t'][e] for e in d['candidate_switch']] +
             [d['cost_h'][e] for e in d['hardening']] +
             [d['cost_u'][l] for l in d['Un']])
    if has_path(raw, 'derived.c'):
        actual = path_value(raw, 'derived.c')
        if not isinstance(actual, list) or len(actual) != len(costs):
            fail('derived.c: expected the ordered concatenation of investment costs')
        for i, (a, e) in enumerate(zip(actual, costs)):
            close_number(a, e, f'derived.c[{i}]')
    alpha = cmath.exp(-1j * 2.0 * math.pi / 3.0)
    if has_path(raw, 'derived.alpha'):
        optional_complex(path_value(raw, 'derived.alpha'), alpha, 'derived.alpha')
    if has_path(raw, 'derived.phase_exponents'):
        given = path_value(raw, 'derived.phase_exponents')
        if not isinstance(given, dict) or set(given) - set(PHASES):
            fail('derived.phase_exponents: expected an object with keys a, b, and/or c')
        for phase, value in given.items():
            if isinstance(value, bool) or not isinstance(value, int) or value != PHASE_EXP[phase]:
                fail(f'derived.phase_exponents.{phase}: does not match the fixed phase exponent')
    z_expected, a_expected, b_expected = {}, {}, {}
    for edge in d['E']:
        for phase in d['phase_e'][edge]:
            for phase2 in d['phase_e'][edge]:
                z_expected[(edge, phase, phase2)] = complex(d['R'][(edge, phase, phase2)], d['X'][(edge, phase, phase2)])
                factor = 2.0 * alpha ** (PHASE_EXP[phase] - PHASE_EXP[phase2])
                a_expected[(edge, phase, phase2)] = factor * d['R'][(edge, phase, phase2)]
                b_expected[(edge, phase, phase2)] = factor * d['X'][(edge, phase, phase2)]
    optional_complex_matrices(raw, 'derived.Z', d['E'], d['phase_e'], z_expected)
    optional_complex_matrices(raw, 'derived.A', d['E'], d['phase_e'], a_expected)
    optional_complex_matrices(raw, 'derived.B', d['E'], d['phase_e'], b_expected)
    if has_path(raw, 'derived.capacity'):
        cap = path_value(raw, 'derived.capacity')
        if not isinstance(cap, dict):
            fail('derived.capacity: expected an object')
        expected_a = {str(n): math.sin(2.0 * n * math.pi / d['K']) - math.sin(2.0 * (n - 1) * math.pi / d['K']) for n in range(1, d['K'] + 1)}
        expected_b = {str(n): math.cos(2.0 * n * math.pi / d['K']) - math.cos(2.0 * (n - 1) * math.pi / d['K']) for n in range(1, d['K'] + 1)}
        for key, expected in (('a', expected_a), ('b', expected_b)):
            if key in cap:
                given = cap[key]
                if not isinstance(given, dict) or set(given) != set(expected):
                    fail(f'derived.capacity.{key}: keys must be 1 through K')
                for n, value in expected.items():
                    close_number(given[n], value, f'derived.capacity.{key}.{n}')
        if 'r' in cap:
            close_number(cap['r'], math.sin(2.0 * math.pi / d['K']), 'derived.capacity.r')
    if has_path(raw, 'derived.M_comm'):
        value = path_value(raw, 'derived.M_comm')
        if isinstance(value, bool) or not isinstance(value, int) or value != len(d['control_points']):
            fail('derived.M_comm: does not match the control-point set cardinality')
    flow = {phase: sum(d['demand_p'].get((bus, phase), 0.0) for bus in d['N']) for phase in PHASES}
    if has_path(raw, 'derived.M_flow'):
        given = path_value(raw, 'derived.M_flow')
        if not isinstance(given, dict) or set(given) != set(PHASES):
            fail('derived.M_flow: phase keys must be a, b, and c')
        for phase in PHASES:
            close_number(given[phase], flow[phase], f'derived.M_flow.{phase}')


def validate_instance(raw):
    if not isinstance(raw, dict):
        fail('Instance root must be an object')
    metadata = path_value(raw, 'metadata')
    if not isinstance(metadata, dict):
        fail('metadata: expected an object')
    if not isinstance(path_value(raw, 'metadata.instance_id'), str):
        fail('metadata.instance_id: expected a string')
    if path_value(raw, 'metadata.size') not in ('small', 'medium', 'large'):
        fail('metadata.size: expected small, medium, or large')
    scale = path_value(raw, 'metadata.scale')
    seed = path_value(raw, 'metadata.seed')
    if isinstance(scale, bool) or not isinstance(scale, int) or scale < 1:
        fail('metadata.scale: expected an integer greater than or equal to 1')
    if isinstance(seed, bool) or not isinstance(seed, int):
        fail('metadata.seed: expected an integer')
    if not isinstance(path_value(raw, 'metadata.generator'), str):
        fail('metadata.generator: expected a string')

    S = read_ids(raw, 'scenarios')
    N = read_ids(raw, 'distribution.nodes')
    E = read_ids(raw, 'distribution.edges')
    CN = read_ids(raw, 'communication.nodes')
    CE = read_ids(raw, 'communication.edges')
    dummy = path_value(raw, 'communication.dummy_node')
    control = read_ids(raw, 'communication.control_points')
    existing_edges = read_ids(raw, 'assets.existing_edges')
    candidate_edges = read_ids(raw, 'assets.candidate_edges')
    existing_switch = read_ids(raw, 'assets.existing_switch_edges')
    candidate_switch = read_ids(raw, 'assets.candidate_switch_edges')
    hardening = read_ids(raw, 'assets.hardening_eligible_edges')
    U0 = read_ids(raw, 'generators.existing')
    Un = read_ids(raw, 'generators.candidate')
    transformers = read_ids(raw, 'distribution.transformers')
    critical = read_ids(raw, 'distribution.critical_load_buses')
    cycles = path_value(raw, 'distribution.cycles')
    if not isinstance(cycles, list):
        fail('distribution.cycles: expected an array of edge-ID arrays')
    for ci, cycle in enumerate(cycles):
        if not isinstance(cycle, list):
            fail(f'distribution.cycles[{ci}]: expected an array')
        tokens = [id_token(e, f'distribution.cycles[{ci}]') for e in cycle]
        if len(set(tokens)) != len(tokens):
            fail(f'distribution.cycles[{ci}]: duplicate edge IDs are not allowed')
        validate_members(cycle, E, f'distribution.cycles[{ci}]')

    def unique_disjoint(left, right, path):
        a = {id_token(x, path) for x in left}
        b = {id_token(x, path) for x in right}
        if a & b:
            fail(f'{path}: partitions must be disjoint')

    unique_disjoint(E, CE, 'distribution.edges and communication.edges')
    unique_disjoint(existing_edges, candidate_edges, 'assets.existing_edges and assets.candidate_edges')
    unique_disjoint(U0, Un, 'generators.existing and generators.candidate')
    unique_disjoint(existing_switch, candidate_switch, 'switch-edge partitions')
    all_edges = E + CE
    if {id_token(x, 'assets.existing_edges') for x in existing_edges + candidate_edges} != {id_token(x, 'integrated edges') for x in all_edges}:
        fail('assets.existing_edges and assets.candidate_edges must partition the integrated edge set')
    validate_members(existing_edges + candidate_edges, all_edges, 'assets edge partition')
    validate_members(existing_switch + candidate_switch, E, 'switch-edge sets')
    validate_members(hardening, all_edges, 'assets.hardening_eligible_edges')
    validate_members(transformers, E, 'distribution.transformers')
    validate_members(critical, N, 'distribution.critical_load_buses')
    validate_members(control, CN, 'communication.control_points')
    if id_token(dummy, 'communication.dummy_node') not in {id_token(i, 'communication.nodes') for i in CN}:
        fail('communication.dummy_node must be a communication node')
    switchable = existing_switch + candidate_switch
    Et_tokens = {id_token(e, 'switch edges') for e in switchable}
    if any(id_token(e, 'candidate edge') in {id_token(x, 'distribution edges') for x in E} and id_token(e, 'candidate edge') not in {id_token(x, 'existing switch edges') for x in existing_switch} for e in candidate_edges):
        fail('Candidate distribution lines must have existing switch availability')

    phase_i = phase_mapping(raw, 'phases.buses', N)
    phase_e = phase_mapping(raw, 'phases.edges', E)
    U = U0 + Un
    phase_l = phase_mapping(raw, 'phases.generators', U)
    for edge in transformers:
        if not phase_e[edge]:
            fail(f'Transformer {edge!r} must have a nonempty phase set')

    head_raw = indexed_object(path_value(raw, 'topology.edge_head'), all_edges, 'topology.edge_head')
    tail_raw = indexed_object(path_value(raw, 'topology.edge_tail'), all_edges, 'topology.edge_tail')
    head, tail = {}, {}
    for edge in all_edges:
        allowed = CN if id_token(edge, 'edge') in {id_token(x, 'communication edge') for x in CE} else N
        allowed_tokens = {id_token(x, 'endpoint set') for x in allowed}
        for rawmap, dest, path in ((head_raw, head, 'topology.edge_head'), (tail_raw, tail, 'topology.edge_tail')):
            endpoint = rawmap[edge]
            if id_token(endpoint, path) not in allowed_tokens:
                fail(f'{path}[{edge!r}]: endpoint {endpoint!r} is not in the corresponding node set')
            dest[edge] = endpoint

    gen_bus_raw = indexed_object(path_value(raw, 'generators.bus'), U, 'generators.bus')
    gen_bus = {}
    for gen in U:
        bus = gen_bus_raw[gen]
        if id_token(bus, 'generators.bus') not in {id_token(x, 'distribution.nodes') for x in N}:
            fail(f'generators.bus[{gen!r}]: bus is not in distribution.nodes')
        gen_bus[gen] = bus
    gen_cp_raw = indexed_object(path_value(raw, 'communication.generator_control_point'), U, 'communication.generator_control_point')
    switch_cp_raw = indexed_object(path_value(raw, 'communication.switch_control_point'), switchable, 'communication.switch_control_point')
    control_tokens = {id_token(x, 'communication.control_points') for x in control}
    gen_cp, switch_cp = {}, {}
    for gen in U:
        cp = gen_cp_raw[gen]
        if id_token(cp, 'communication.generator_control_point') not in control_tokens:
            fail(f'communication.generator_control_point[{gen!r}]: value is not a control point')
        gen_cp[gen] = cp
    for edge in switchable:
        cp = switch_cp_raw[edge]
        if id_token(cp, 'communication.switch_control_point') not in control_tokens:
            fail(f'communication.switch_control_point[{edge!r}]: value is not a control point')
        switch_cp[edge] = cp

    cost_x = scalar_map(raw, 'costs.candidate_edges', candidate_edges)
    cost_t = scalar_map(raw, 'costs.candidate_switches', candidate_switch)
    cost_h = scalar_map(raw, 'costs.hardening', hardening)
    cost_u = scalar_map(raw, 'costs.candidate_generators', Un)
    cap_p = entity_phase_map(raw, 'generation.real_capacity', U, phase_l)
    cap_q = entity_phase_map(raw, 'generation.reactive_capacity', U, phase_l)
    demand_p = entity_phase_map(raw, 'demand.real', N, phase_i)
    demand_q = entity_phase_map(raw, 'demand.reactive', N, phase_i)
    eta_c = finite_number(path_value(raw, 'service.critical_fraction'), 'service.critical_fraction')
    eta_t = finite_number(path_value(raw, 'service.total_fraction'), 'service.total_fraction')
    thermal = entity_phase_map(raw, 'lines.thermal_limit', E, phase_e)
    beta_l = scalar_map(raw, 'transformers.lower_sharing', transformers)
    beta_u = scalar_map(raw, 'transformers.upper_sharing', transformers)
    voltage_l = entity_phase_map(raw, 'voltage.lower_magnitude', N, phase_i)
    voltage_u = entity_phase_map(raw, 'voltage.upper_magnitude', N, phase_i)
    R = matrix_map(raw, 'impedance.real', E, phase_e)
    X = matrix_map(raw, 'impedance.imaginary', E, phase_e)
    K = path_value(raw, 'capacity.polygon_sides')
    if isinstance(K, bool) or not isinstance(K, int) or K < 1:
        fail('capacity.polygon_sides must be a positive integer as specified by the fixed model')

    # Model lines 15, 90 and 172 require explicit D_s, even for empty sets.
    damaged = indexed_object(path_value(raw, 'damage'), S, 'damage')
    for scenario in S:
        values = damaged[scenario]
        if not isinstance(values, list):
            fail(f'damage[{scenario!r}]: expected an edge-ID array')
        if len({id_token(e, 'damaged edge') for e in values}) != len(values):
            fail(f'damage[{scenario!r}]: duplicate edge IDs')
        validate_members(values, all_edges, f'damage[{scenario!r}]')

    d = {
        'S': S, 'N': N, 'E': E, 'CN': CN, 'CE': CE, 'all_edges': all_edges,
        'dummy': dummy, 'control_points': control, 'existing_edges': existing_edges,
        'candidate_edges': candidate_edges, 'existing_switch': existing_switch,
        'candidate_switch': candidate_switch, 'switchable': switchable,
        'hardening': hardening, 'U0': U0, 'Un': Un, 'U': U,
        'transformers': transformers, 'critical': critical, 'cycles': cycles,
        'phase_i': phase_i, 'phase_e': phase_e, 'phase_l': phase_l,
        'head': head, 'tail': tail, 'gen_bus': gen_bus, 'gen_cp': gen_cp,
        'switch_cp': switch_cp, 'cost_x': cost_x, 'cost_t': cost_t,
        'cost_h': cost_h, 'cost_u': cost_u, 'cap_p': cap_p, 'cap_q': cap_q,
        'demand_p': demand_p, 'demand_q': demand_q, 'eta_c': eta_c, 'eta_t': eta_t,
        'thermal': thermal, 'beta_l': beta_l, 'beta_u': beta_u,
        'voltage_l': voltage_l, 'voltage_u': voltage_u, 'R': R, 'X': X,
        'K': K, 'damaged': damaged,
    }
    d['cycle_edges'] = list(dict.fromkeys(e for cycle in cycles for e in cycle))
    d['M_flow'] = {phase: sum(demand_p.get((bus, phase), 0.0) for bus in N) for phase in PHASES}
    d['M_comm'] = len(control)
    validate_optional_derived(raw, d)
    return d


def safe_status_name(code):
    names = ('OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED', 'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT')
    for name in names:
        if hasattr(GRB, name) and int(getattr(GRB, name)) == int(code):
            return name
    return f'STATUS_{int(code)}'


def build_model(d):
    model = gp.Model('finite_scenario_investment_operation')
    model.Params.NonConvex = 2
    model.Params.Threads = 2
    try:
        model.Params.InfUnbdInfo = 1
    except Exception:
        pass
    counters = {}

    def make_family(name, keys, vtype=GRB.CONTINUOUS, lb=0.0, ub=GRB.INFINITY):
        result = {}
        for key in keys:
            counters[name] = counters.get(name, 0) + 1
            result[key] = model.addVar(lb=lb, ub=ub, vtype=vtype, name=f'{name}_{counters[name]}')
        return result

    d['endpoints'] = {}
    d['incident'] = {bus: [] for bus in d['N']}
    n_tokens = {id_token(bus, 'bus'): bus for bus in d['N']}
    for edge in d['E']:
        endpoints = [d['head'][edge]]
        if id_token(d['tail'][edge], 'endpoint') != id_token(d['head'][edge], 'endpoint'):
            endpoints.append(d['tail'][edge])
        d['endpoints'][edge] = endpoints
        for bus in endpoints:
            d['incident'][n_tokens[id_token(bus, 'endpoint')]].append(edge)

    V = {}
    V['w_x'] = make_family('investment_candidate_edge', d['candidate_edges'], GRB.BINARY)
    V['w_t'] = make_family('investment_candidate_switch', d['candidate_switch'], GRB.BINARY)
    V['w_h'] = make_family('investment_hardening', d['hardening'], GRB.BINARY)
    V['w_u'] = make_family('investment_candidate_generator', d['Un'], GRB.BINARY)
    S, Eall = d['S'], d['all_edges']
    V['x'] = make_family('scenario_edge_availability', [(s, e) for s in S for e in Eall], GRB.BINARY)
    V['t'] = make_family('scenario_switch_use', [(s, e) for s in S for e in Eall], GRB.BINARY)
    V['h'] = make_family('scenario_hardening', [(s, e) for s in S for e in Eall], GRB.BINARY)
    V['u'] = make_family('scenario_generator_availability', [(s, l) for s in S for l in d['U']], GRB.BINARY)
    V['z'] = make_family('scenario_edge_activity', [(s, e) for s in S for e in d['E']], GRB.BINARY)
    V['b'] = make_family('scenario_real_direction', [(s, e) for s in S for e in d['E']], GRB.BINARY)
    V['b0'] = make_family('scenario_reactive_direction', [(s, e) for s in S for e in d['E']], GRB.BINARY)
    V['y'] = make_family('scenario_cycle_indicator', [(s, e) for s in S for e in d['cycle_edges']], GRB.BINARY)
    endpoint_phases = [(s, e, i, k) for s in S for e in d['E'] for i in d['endpoints'][e] for k in d['phase_e'][e]]
    V['p'] = make_family('endpoint_real_flow', endpoint_phases, GRB.CONTINUOUS, -GRB.INFINITY, GRB.INFINITY)
    V['q'] = make_family('endpoint_reactive_flow', endpoint_phases, GRB.CONTINUOUS, -GRB.INFINITY, GRB.INFINITY)
    V['gp'] = make_family('real_generation', [(s, l, k) for s in S for l in d['U'] for k in d['phase_l'][l]], GRB.CONTINUOUS, 0.0, GRB.INFINITY)
    V['gq'] = make_family('reactive_generation', [(s, l, k) for s in S for l in d['U'] for k in d['phase_l'][l]], GRB.CONTINUOUS, -GRB.INFINITY, GRB.INFINITY)
    V['dp'] = make_family('delivered_real_load', [(s, i, k) for s in S for i in d['N'] for k in d['phase_i'][i]], GRB.CONTINUOUS, 0.0, GRB.INFINITY)
    V['dq'] = make_family('delivered_reactive_load', [(s, i, k) for s in S for i in d['N'] for k in d['phase_i'][i]], GRB.CONTINUOUS, 0.0, GRB.INFINITY)
    V['v'] = make_family('quared_voltage', [(s, i, k) for s in S for i in d['N'] for k in d['phase_i'][i]], GRB.CONTINUOUS, -GRB.INFINITY, GRB.INFINITY)
    V['f'] = make_family('communication_flow', [(s, e) for s in S for e in d['CE']], GRB.CONTINUOUS, -GRB.INFINITY, GRB.INFINITY)
    V['gamma'] = make_family('control_connectivity', [(s, i) for s in S for i in d['control_points']], GRB.CONTINUOUS, -GRB.INFINITY, GRB.INFINITY)

    cost_terms = [d['cost_x'][e] * V['w_x'][e] for e in d['candidate_edges']]
    cost_terms += [d['cost_t'][e] * V['w_t'][e] for e in d['candidate_switch']]
    cost_terms += [d['cost_h'][e] * V['w_h'][e] for e in d['hardening']]
    cost_terms += [d['cost_u'][l] * V['w_u'][l] for l in d['Un']]
    model.setObjective(gp.quicksum(cost_terms), GRB.MINIMIZE)
    name_count = {}

    def add(label, expression):
        name_count[label] = name_count.get(label, 0) + 1
        model.addConstr(expression, name=f'{label}[{name_count[label]}]')

    existing_edge_tokens = {id_token(e, 'existing edge') for e in d['existing_edges']}
    candidate_edge_tokens = {id_token(e, 'candidate edge') for e in d['candidate_edges']}
    existing_switch_tokens = {id_token(e, 'existing switch') for e in d['existing_switch']}
    candidate_switch_tokens = {id_token(e, 'candidate switch') for e in d['candidate_switch']}
    hard_tokens = {id_token(e, 'hardening edge') for e in d['hardening']}
    existing_gen_tokens = {id_token(l, 'existing generator') for l in d['U0']}
    candidate_gen_tokens = {id_token(l, 'candidate generator') for l in d['Un']}
    switch_tokens = {id_token(e, 'switchable edge') for e in d['switchable']}
    edge_tokens = {id_token(e, 'distribution edge') for e in d['E']}
    integrated_tokens = {id_token(e, 'integrated edge') for e in Eall}

    for s in S:
        for e in d['candidate_edges']:
            add('Investment_links_candidate_edge', V['w_x'][e] >= V['x'][(s, e)])
        for e in d['candidate_switch']:
            add('Investment_links_candidate_switch', V['w_t'][e] >= V['t'][(s, e)])
        for e in d['hardening']:
            add('Investment_links_hardening', V['w_h'][e] >= V['h'][(s, e)])
        for l in d['Un']:
            add('Investment_links_candidate_generator', V['w_u'][l] >= V['u'][(s, l)])
        damage_tokens = {id_token(e, 'damaged edge') for e in d['damaged'][s]}
        for e in d['existing_edges']:
            if id_token(e, 'edge') not in damage_tokens:
                add('Existing_undamaged_edge_fixings', V['x'][(s, e)] == 1)
        for e in Eall:
            if id_token(e, 'edge') not in switch_tokens:
                add('Non_switchable_edge_fixings', V['t'][(s, e)] == 0)
            if id_token(e, 'edge') not in hard_tokens:
                add('Non_eligible_hardening_fixings', V['h'][(s, e)] == 0)
        for l in d['U0']:
            add('Existing_generator_fixings', V['u'][(s, l)] == 1)

        for i in d['N']:
            gens = [l for l in d['U'] if id_token(d['gen_bus'][l], 'generator bus') == id_token(i, 'bus')]
            for k in d['phase_i'][i]:
                gen_p = gp.quicksum(V['gp'][(s, l, k)] for l in gens if (s, l, k) in V['gp'])
                gen_q = gp.quicksum(V['gq'][(s, l, k)] for l in gens if (s, l, k) in V['gq'])
                edge_p = gp.quicksum(V['p'][(s, e, i, k)] for e in d['incident'][i] if k in d['phase_e'][e])
                edge_q = gp.quicksum(V['q'][(s, e, i, k)] for e in d['incident'][i] if k in d['phase_e'][e])
                add('Real_power_balance', gen_p - V['dp'][(s, i, k)] == edge_p)
                add('Reactive_power_balance', gen_q - V['dq'][(s, i, k)] == edge_q)

        for e in d['E']:
            head = d['head'][e]
            for k in d['phase_e'][e]:
                thermal = d['thermal'][(e, k)]
                add('Real_flow_directional_lower', -thermal * V['b'][(s, e)] <= V['p'][(s, e, head, k)])
                add('Real_flow_directional_upper', V['p'][(s, e, head, k)] <= thermal * (1 - V['b'][(s, e)]))
                add('Reactive_flow_directional_lower', -thermal * V['b0'][(s, e)] <= V['q'][(s, e, head, k)])
                add('Reactive_flow_directional_upper', V['q'][(s, e, head, k)] <= thermal * (1 - V['b0'][(s, e)]))

        for e in d['transformers']:
            phases = d['phase_e'][e]
            count = len(phases)
            head = d['head'][e]
            hp = gp.quicksum(V['p'][(s, e, head, r)] for r in phases)
            hq = gp.quicksum(V['q'][(s, e, head, r)] for r in phases)
            lo, hi = d['beta_l'][e], d['beta_u'][e]
            for k in phases:
                add('Transformer_real_flow_lower_phase_sharing', lo * hp + (hi - lo) * V['b'][(s, e)] * hp <= count * V['p'][(s, e, head, k)])
                add('Transformer_real_flow_upper_phase_sharing', count * V['p'][(s, e, head, k)] <= hi * hp + (lo - hi) * V['b'][(s, e)] * hp)
                add('Transformer_reactive_flow_lower_phase_sharing', lo * hq + (hi - lo) * V['b0'][(s, e)] * hq <= count * V['q'][(s, e, head, k)])
                add('Transformer_reactive_flow_upper_phase_sharing', count * V['q'][(s, e, head, k)] <= hi * hq + (lo - hi) * V['b0'][(s, e)] * hq)

        for l in d['U']:
            for k in d['phase_l'][l]:
                gp_var, gq_var = V['gp'][(s, l, k)], V['gq'][(s, l, k)]
                add('Real_generation_bounds', gp_var <= d['cap_p'][(l, k)] * V['u'][(s, l)])
                add('Reactive_generation_upper_bound', gq_var <= d['cap_q'][(l, k)] * V['u'][(s, l)])
                cp = d['gen_cp'][l]
                add('Real_generation_communication_gate', gp_var <= d['cap_p'][(l, k)] * V['gamma'][(s, cp)])
                add('Reactive_generation_communication_gate', gq_var <= d['cap_q'][(l, k)] * V['gamma'][(s, cp)])
        for i in d['N']:
            for k in d['phase_i'][i]:
                add('Real_delivered_load_bounds', V['dp'][(s, i, k)] <= d['demand_p'][(i, k)])
                add('Reactive_delivered_load_bounds', V['dq'][(s, i, k)] <= d['demand_q'][(i, k)])
        for k in PHASES:
            crit_p = gp.quicksum(V['dp'][(s, i, k)] for i in d['critical'] if (s, i, k) in V['dp'])
            crit_q = gp.quicksum(V['dq'][(s, i, k)] for i in d['critical'] if (s, i, k) in V['dq'])
            total_p = gp.quicksum(V['dp'][(s, i, k)] for i in d['N'] if (s, i, k) in V['dp'])
            total_q = gp.quicksum(V['dq'][(s, i, k)] for i in d['N'] if (s, i, k) in V['dq'])
            demand_crit_p = sum(d['demand_p'].get((i, k), 0.0) for i in d['critical'])
            demand_crit_q = sum(d['demand_q'].get((i, k), 0.0) for i in d['critical'])
            demand_total_p = sum(d['demand_p'].get((i, k), 0.0) for i in d['N'])
            demand_total_q = sum(d['demand_q'].get((i, k), 0.0) for i in d['N'])
            add('Critical_real_load_service', crit_p >= d['eta_c'] * demand_crit_p)
            add('Critical_reactive_load_service', crit_q >= d['eta_c'] * demand_crit_q)
            add('Total_real_load_service', total_p >= d['eta_t'] * demand_total_p)
            add('Total_reactive_load_service', total_q >= d['eta_t'] * demand_total_q)

        for i in d['control_points']:
            incoming = gp.quicksum(V['f'][(s, e)] for e in d['CE'] if id_token(d['tail'][e], 'communication endpoint') == id_token(i, 'control point'))
            outgoing = gp.quicksum(V['f'][(s, e)] for e in d['CE'] if id_token(d['head'][e], 'communication endpoint') == id_token(i, 'control point'))
            add('Control_point_communication_balance', incoming - outgoing == V['gamma'][(s, i)])
        control_tokens = {id_token(i, 'control point') for i in d['control_points']}
        dummy_token = id_token(d['dummy'], 'dummy node')
        for i in d['CN']:
            if id_token(i, 'communication node') not in control_tokens and id_token(i, 'communication node') != dummy_token:
                incoming = gp.quicksum(V['f'][(s, e)] for e in d['CE'] if id_token(d['tail'][e], 'communication endpoint') == id_token(i, 'communication node'))
                outgoing = gp.quicksum(V['f'][(s, e)] for e in d['CE'] if id_token(d['head'][e], 'communication endpoint') == id_token(i, 'communication node'))
                add('Non_control_non_dummy_communication_balance', incoming - outgoing == 0)
        for e in d['CE']:
            add('Communication_flow_availability_lower', -d['M_comm'] * V['x'][(s, e)] <= V['f'][(s, e)])
            add('Communication_flow_availability_upper', V['f'][(s, e)] <= d['M_comm'] * V['x'][(s, e)])
        for e in d['switchable']:
            add('Switch_communication_gate', V['t'][(s, e)] <= V['gamma'][(s, d['switch_cp'][e])])
        for i in d['control_points']:
            add('Control_point_connectivity_lower', 0 <= V['gamma'][(s, i)])
            add('Control_point_connectivity_upper', V['gamma'][(s, i)] <= 1)

        for e in Eall:
            add('Availability_dominates_switch_use', V['x'][(s, e)] >= V['t'][(s, e)])
        for e in d['E']:
            add('Distribution_edge_activity_definition', V['z'][(s, e)] == V['x'][(s, e)] - V['t'][(s, e)])
        for e in d['damaged'][s]:
            add('Damaged_edge_availability_and_hardening', V['x'][(s, e)] == V['h'][(s, e)])
        for cycle in d['cycles']:
            add('Cycle_inequalities', gp.quicksum(V['y'][(s, e)] for e in cycle) <= len(cycle) - 1)
        for cycle in d['cycles']:
            for e in cycle:
                endpoints_e = {id_token(d['head'][e], 'endpoint'), id_token(d['tail'][e], 'endpoint')}
                for other in d['E']:
                    endpoints_other = {id_token(d['head'][other], 'endpoint'), id_token(d['tail'][other], 'endpoint')}
                    if endpoints_e == endpoints_other:
                        add('Parallel_edge_endpoint_topology', V['z'][(s, other)] <= V['y'][(s, e)])

        # Balanced, lossless branch model. Each endpoint flow is positive
        # OUT OF its own bus, so the two endpoints sum to zero.
        # Gamma uses phase phasors (1, alpha, alpha**2), matching source p14.
        # This repairs source-extraction omissions rather than imposing an
        # imaginary-part equation on a real squared-voltage approximation.
        for e in d['E']:
            i, j = d['head'][e], d['tail'][e]
            if i == j:
                raise ValueError('Physical distribution lines cannot be self-loops')
            for k in d['phase_e'][e]:
                add('Lossless_real_endpoint_conservation',
                    V['p'][(s,e,i,k)] + V['p'][(s,e,j,k)] == 0)
                add('Lossless_reactive_endpoint_conservation',
                    V['q'][(s,e,i,k)] + V['q'][(s,e,j,k)] == 0)
                terms=[]
                for k2 in d['phase_e'][e]:
                    alpha=cmath.exp(-1j*2.0*math.pi/3.0)
                    gamma=alpha**(PHASE_EXP[k2]-PHASE_EXP[k])
                    coefficient=2.0*gamma*complex(d['R'][(e,k,k2)],-d['X'][(e,k,k2)])
                    terms.extend((coefficient.real*V['p'][(s,e,i,k2)],
                                  -coefficient.imag*V['q'][(s,e,i,k2)]))
                residual=V['v'][(s,i,k)]-V['v'][(s,j,k)]-gp.quicksum(terms)
                # Inactive flows are zero by existing activity rows; therefore
                # this bound is exact for all allowed inactive voltage pairs.
                mv=max(d['voltage_u'][(i,k)]**2-d['voltage_l'][(j,k)]**2,
                       d['voltage_u'][(j,k)]**2-d['voltage_l'][(i,k)]**2)
                add('Active_line_voltage_drop_upper',residual<=mv*(1-V['z'][(s,e)]))
                add('Active_line_voltage_drop_lower',residual>=-mv*(1-V['z'][(s,e)]))
        for i in d['N']:
            for k in d['phase_i'][i]:
                var = V['v'][(s, i, k)]
                add('Squared_voltage_lower_bound', d['voltage_l'][(i, k)] ** 2 <= var)
                add('Squared_voltage_upper_bound', var <= d['voltage_u'][(i, k)] ** 2)

        a_coeff = {n: math.sin(2.0 * n * math.pi / d['K']) - math.sin(2.0 * (n - 1) * math.pi / d['K']) for n in range(1, d['K'] + 1)}
        b_coeff = {n: math.cos(2.0 * n * math.pi / d['K']) - math.cos(2.0 * (n - 1) * math.pi / d['K']) for n in range(1, d['K'] + 1)}
        radius = math.sin(2.0 * math.pi / d['K'])
        for e in d['E']:
            z = V['z'][(s, e)]
            for i in d['endpoints'][e]:
                for k in d['phase_e'][e]:
                    pvar, qvar = V['p'][(s, e, i, k)], V['q'][(s, e, i, k)]
                    for n in range(1, d['K'] + 1):
                        add('Polygonal_thermal_capacity', a_coeff[n] * pvar - b_coeff[n] * qvar <= radius * d['thermal'][(e, k)])
                    bound = d['M_flow'][k]
                    add('Real_flow_activity_lower', -bound * z <= pvar)
                    add('Real_flow_activity_upper', pvar <= bound * z)
                    add('Reactive_flow_activity_lower', -bound * z <= qvar)
                    add('Reactive_flow_activity_upper', qvar <= bound * z)

    model.update()
    return model, V


def coefficient_summary(values):
    nonzero = [float(v) for v in values if math.isfinite(float(v)) and float(v) != 0.0]
    if not nonzero:
        return {'nonzero_count': 0}
    magnitudes = [abs(v) for v in nonzero]
    return {
        'nonzero_count': len(nonzero),
        'minimum': min(nonzero),
        'maximum': max(nonzero),
        'minimum_absolute': min(magnitudes),
        'maximum_absolute': max(magnitudes),
    }


def model_diagnostics(model):
    metadata = {'coefficient_statistics': {}, 'gurobi_warnings': [], 'diagnostics_skipped': []}
    counts = {}
    for attr in ('NumVars', 'NumBinVars', 'NumIntVars', 'NumConstrs', 'NumQConstrs', 'NumNZs', 'NumQNZs', 'IsMIP'):
        try:
            value = model.getAttr(attr)
            counts[attr] = int(value) if attr != 'IsMIP' else bool(value)
        except Exception:
            pass
    metadata['model_statistics'] = counts
    try:
        metadata['coefficient_statistics']['objective'] = coefficient_summary([var.Obj for var in model.getVars()])
    except Exception as exc:
        metadata.setdefault('statistics_unavailable', []).append(f'objective coefficients: {exc}')
    try:
        linear = []
        for constraint in model.getConstrs():
            row = model.getRow(constraint)
            for pos in range(row.size()):
                linear.append(row.getCoeff(pos))
        metadata['coefficient_statistics']['linear_constraints'] = coefficient_summary(linear)
    except Exception as exc:
        metadata.setdefault('statistics_unavailable', []).append(f'linear constraint coefficients: {exc}')
    try:
        qlinear, qterms = [], []
        for constraint in model.getQConstrs():
            row = model.getQCRow(constraint)
            lin = row.getLinExpr()
            for pos in range(lin.size()):
                qlinear.append(lin.getCoeff(pos))
            for pos in range(row.size()):
                qterms.append(row.getCoeff(pos))
        metadata['coefficient_statistics']['quadratic_constraint_linear_terms'] = coefficient_summary(qlinear)
        metadata['coefficient_statistics']['quadratic_constraint_terms'] = coefficient_summary(qterms)
    except Exception as exc:
        metadata.setdefault('statistics_unavailable', []).append(f'quadratic constraint coefficients: {exc}')
    try:
        vars_ = model.getVars()
        lbs = [float(var.LB) for var in vars_ if math.isfinite(float(var.LB))]
        ubs = [float(var.UB) for var in vars_ if math.isfinite(float(var.UB))]
        metadata['coefficient_statistics']['finite_variable_lower_bounds'] = coefficient_summary(lbs)
        metadata['coefficient_statistics']['finite_variable_upper_bounds'] = coefficient_summary(ubs)
    except Exception as exc:
        metadata.setdefault('statistics_unavailable', []).append(f'variable bounds: {exc}')
    warnings = metadata['gurobi_warnings']
    for key, stats in metadata['coefficient_statistics'].items():
        if stats.get('nonzero_count', 0) and stats.get('minimum_absolute', 0.0) > 0.0:
            ratio = stats['maximum_absolute'] / stats['minimum_absolute']
            if ratio > 1e9:
                warnings.append(f'{key} coefficient magnitude ratio is {ratio:.6g}')
            if stats['maximum_absolute'] > 1e9:
                warnings.append(f'{key} contains a coefficient magnitude greater than 1e9')
    return metadata


def add_gurobi_warning_callback(warnings):
    needles = ('warning', 'numerical', 'ill-conditioned', 'large coefficient', 'poor scaling', 'constraint violation')

    def callback(model, where):
        try:
            if where == GRB.Callback.MESSAGE:
                message = str(model.cbGet(GRB.Callback.MSG_STRING)).strip()
                if any(term in message.lower() for term in needles) and message not in warnings:
                    warnings.append(message)
        except Exception:
            pass
    return callback


def remaining_seconds(deadline):
    return max(0.0, deadline - time.monotonic())


def set_remaining_time_limit(model, deadline, cli_limit, reserve=0.2):
    remaining = remaining_seconds(deadline)
    allowed = max(0.001, min(float(cli_limit), remaining - reserve))
    model.Params.TimeLimit = allowed
    return allowed


def status_code(model):
    try:
        return int(model.Status)
    except Exception:
        return None


def quality_values(model):
    result = {}
    try:
        result['sol_count'] = int(model.SolCount)
    except Exception:
        result['sol_count'] = None
    if result['sol_count']:
        for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
            try:
                value = float(model.getAttr(attr))
                result[key] = value if math.isfinite(value) else None
            except Exception:
                result[key] = None
    return result


def serialize_solution(d, V):
    def vval(var):
        return float(var.X)

    def simple(family, scenario, entities):
        return {str(entity): vval(V[family][(scenario, entity)]) for entity in entities}

    def entity_phase(family, scenario, entities, phases):
        return {str(entity): {phase: vval(V[family][(scenario, entity, phase)]) for phase in phases[entity]} for entity in entities}

    investments = {
        'candidate_edges': {str(e): vval(V['w_x'][e]) for e in d['candidate_edges']},
        'candidate_switches': {str(e): vval(V['w_t'][e]) for e in d['candidate_switch']},
        'hardening': {str(e): vval(V['w_h'][e]) for e in d['hardening']},
        'candidate_generators': {str(l): vval(V['w_u'][l]) for l in d['Un']},
        'investment_vector': [vval(V['w_x'][e]) for e in d['candidate_edges']] + [vval(V['w_t'][e]) for e in d['candidate_switch']] + [vval(V['w_h'][e]) for e in d['hardening']] + [vval(V['w_u'][l]) for l in d['Un']],
    }
    scenarios = {}
    for s in d['S']:
        flows_p, flows_q = {}, {}
        for e in d['E']:
            ep_p, ep_q = {}, {}
            for i in d['endpoints'][e]:
                ep_p[str(i)] = {k: vval(V['p'][(s, e, i, k)]) for k in d['phase_e'][e]}
                ep_q[str(i)] = {k: vval(V['q'][(s, e, i, k)]) for k in d['phase_e'][e]}
            flows_p[str(e)], flows_q[str(e)] = ep_p, ep_q
        scenarios[str(s)] = {
            'edge_availability': simple('x', s, d['all_edges']),
            'switch_use': simple('t', s, d['all_edges']),
            'hardening': simple('h', s, d['all_edges']),
            'generator_availability': simple('u', s, d['U']),
            'edge_activity': simple('z', s, d['E']),
            'real_flow_direction': simple('b', s, d['E']),
            'reactive_flow_direction': simple('b0', s, d['E']),
            'cycle_indicators': simple('y', s, d['cycle_edges']),
            'endpoint_real_flow': flows_p,
            'endpoint_reactive_flow': flows_q,
            'real_generation': entity_phase('gp', s, d['U'], d['phase_l']),
            'reactive_generation': entity_phase('gq', s, d['U'], d['phase_l']),
            'delivered_real_load': entity_phase('dp', s, d['N'], d['phase_i']),
            'delivered_reactive_load': entity_phase('dq', s, d['N'], d['phase_i']),
            'squared_voltage': entity_phase('v', s, d['N'], d['phase_i']),
            'communication_flow': simple('f', s, d['CE']),
            'control_connectivity': simple('gamma', s, d['control_points']),
        }
    return {'investments': investments, 'scenarios': scenarios}


def incumbent_snapshot(model, d, V):
    try:
        if int(model.SolCount) <= 0:
            return None
        result = {
            'objective_value': float(model.ObjVal),
            'variables': serialize_solution(d, V),
            'quality': quality_values(model),
        }
        return result
    except Exception:
        return None


def run_watchdog_diagnostic(model, deadline, function, reserve=0.25):
    budget = remaining_seconds(deadline) - reserve
    if budget <= 0.05:
        return False, None, 'insufficient_remaining_budget'
    fired = {'value': False}

    def stop_model():
        fired['value'] = True
        try:
            model.terminate()
        except Exception:
            pass

    timer = threading.Timer(budget, stop_model)
    timer.daemon = True
    timer.start()
    try:
        value = function()
        return True, value, 'watchdog_terminated' if fired['value'] else None
    except Exception as exc:
        return False, str(exc), 'watchdog_terminated' if fired['value'] else None
    finally:
        timer.cancel()


def solve_model(model, d, V, cli_limit, deadline, metadata):
    warnings = metadata['gurobi_warnings']
    callback = add_gurobi_warning_callback(warnings)
    if remaining_seconds(deadline) <= 0.001:
        raise RuntimeError('Time budget exhausted before optimization')
    set_remaining_time_limit(model, deadline, cli_limit)
    model.optimize(callback)
    initial_code = status_code(model)
    initial_name = safe_status_name(initial_code) if initial_code is not None else None
    snapshot = incumbent_snapshot(model, d, V)
    if initial_code == getattr(GRB, 'INF_OR_UNBD', -999):
        metadata['initial_status'] = initial_name
        metadata['status_rechecks'] = []
        remaining = remaining_seconds(deadline)
        if remaining > 0.05:
            model.Params.DualReductions = 0
            model.reset()
            time_limit = set_remaining_time_limit(model, deadline, cli_limit)
            model.optimize(callback)
            code = status_code(model)
            metadata['status_rechecks'].append({
                'parameter_changes': {'DualReductions': 0, 'TimeLimit': time_limit},
                'raw_status': code,
                'status': safe_status_name(code) if code is not None else None,
            })
        else:
            metadata['status_rechecks'].append({
                'parameter_changes': {'DualReductions': 0},
                'raw_status': None,
                'status': None,
                'skipped_due_to_budget': True,
            })
            metadata['diagnostics_skipped'].append({'diagnostic': 'INF_OR_UNBD status recheck', 'reason': 'insufficient_remaining_budget'})
    final_code = status_code(model)
    final_name = safe_status_name(final_code) if final_code is not None else 'STATUS_UNAVAILABLE'
    current = incumbent_snapshot(model, d, V)
    if current is not None:
        snapshot = current
    quality = snapshot['quality'] if snapshot is not None else quality_values(model)
    metadata.update(quality)
    if snapshot is not None and quality.get('sol_count') in (None, 0):
        metadata['sol_count'] = 1

    if final_code == getattr(GRB, 'INFEASIBLE', -998):
        ok, value, reason = run_watchdog_diagnostic(model, deadline, model.computeIIS)
        if ok:
            names = []
            try:
                names.extend(c.ConstrName for c in model.getConstrs() if c.IISConstr)
            except Exception:
                pass
            try:
                names.extend(c.QCName for c in model.getQConstrs() if c.IISQConstr)
            except Exception:
                pass
            metadata['iis_constraints'] = names
        elif reason == 'insufficient_remaining_budget':
            metadata['diagnostics_skipped'].append({'diagnostic': 'IIS', 'reason': reason})
        else:
            metadata['iis_error'] = value
            if reason == 'watchdog_terminated':
                metadata['diagnostics_skipped'].append({'diagnostic': 'IIS', 'reason': reason})

    if final_code == getattr(GRB, 'UNBOUNDED', -997):
        if remaining_seconds(deadline) <= 0.3:
            metadata['diagnostics_skipped'].append({'diagnostic': 'unbounded ray', 'reason': 'insufficient_remaining_budget'})
        else:
            try:
                if bool(model.IsMIP):
                    metadata['diagnostics_skipped'].append({'diagnostic': 'unbounded ray', 'reason': 'model is mixed-integer'})
                else:
                    ray = []
                    for var in model.getVars():
                        value = float(var.UnbdRay)
                        if value != 0.0:
                            ray.append({'variable': var.VarName, 'value': value})
                    metadata['unbounded_ray'] = ray
            except Exception as exc:
                metadata['unbounded_ray_error'] = str(exc)
    elif final_code not in (getattr(GRB, 'INFEASIBLE', -998), getattr(GRB, 'UNBOUNDED', -997)) and remaining_seconds(deadline) <= 0.05:
        metadata['diagnostics_skipped'].append({'diagnostic': 'optional status diagnostics', 'reason': 'insufficient_remaining_budget'})

    objective = snapshot['objective_value'] if snapshot is not None else None
    variables = snapshot['variables'] if snapshot is not None else {}
    try:
        gap = float(model.MIPGap)
        if not math.isfinite(gap):
            gap = None
    except Exception:
        gap = None
    return final_name, final_code, objective, variables, gap


def write_result(path, result):
    directory = os.path.dirname(os.path.abspath(path))
    os.makedirs(directory, exist_ok=True)
    with open(path, 'w', encoding='utf-8') as stream:
        json.dump(result, stream, ensure_ascii=False, allow_nan=False)
        stream.write('\n')


def positive_float(value):
    try:
        result = float(value)
    except ValueError:
        raise argparse.ArgumentTypeError('time limit must be a finite positive number')
    if not math.isfinite(result) or result <= 0.0:
        raise argparse.ArgumentTypeError('time limit must be a finite positive number')
    return result


def main():
    parser = argparse.ArgumentParser(description='Solve the finite scenario investment and operation MIQCP')
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', default=3600, type=positive_float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    if args.time_limit != 3600:parser.error("Current collection requires3600seconds per instance")
    start = time.monotonic()
    deadline = start + args.time_limit
    raw = None
    instance_id = None
    model = None
    d = None
    V = None
    metadata = {'diagnostics_skipped': []}
    result = {
        'instance_id': None,
        'status': 'ERROR',
        'objective_value': None,
        'variables': {},
        'runtime_seconds': None,
        'mip_gap': None,
        'solver_metadata': metadata,
        'error': None,
    }
    try:
        with open(args.instance, 'r', encoding='utf-8') as stream:
            raw = json.load(stream)
        if isinstance(raw, dict) and isinstance(raw.get('metadata'), dict) and 'instance_id' in raw['metadata']:
            instance_id = raw['metadata']['instance_id']
        result['instance_id'] = instance_id
        d = validate_instance(raw)
        model, V = build_model(d)
        metadata.update(model_diagnostics(model))
        if args.validate_only:
            raw_code = status_code(model)
            metadata['raw_status'] = raw_code
            result.update({
                'status': 'VALIDATED',
                'objective_value': None,
                'variables': {},
                'mip_gap': None,
                'error': None,
            })
        else:
            status, code, objective, variables, gap = solve_model(model, d, V, args.time_limit, deadline, metadata)
            metadata['raw_status'] = code
            result.update({
                'status': status,
                'objective_value': objective,
                'variables': variables,
                'mip_gap': gap,
                'error': None,
            })
    except Exception as exc:
        result['status'] = 'MISSING_INPUT' if str(exc).startswith('Missing required field') else 'ERROR'
        result['error'] = str(exc)
        if model is not None:
            code = status_code(model)
            metadata['raw_status'] = code
            if d is not None and V is not None:
                snapshot = incumbent_snapshot(model, d, V)
                if snapshot is not None:
                    result['objective_value'] = snapshot['objective_value']
                    result['variables'] = snapshot['variables']
                    metadata.update(snapshot['quality'])
        result['instance_id'] = instance_id
    if model is not None and model.SolCount:
        result['validation']=_validation.audit_gurobi_model(model)
        result['decision_values']={v.VarName:v.X for v in model.getVars()}
        if not result['validation']['passed']:result['status']='validation_failed'
    result['runtime_seconds'] = max(0.0, time.monotonic() - start)
    result['solver_metadata'] = metadata
    try:
        write_result(args.output, result)
    except Exception as exc:
        fallback = {
            'instance_id': instance_id,
            'status': 'ERROR',
            'objective_value': None,
            'variables': {},
            'runtime_seconds': max(0.0, time.monotonic() - start),
            'mip_gap': None,
            'solver_metadata': {'raw_status': status_code(model) if model is not None else None},
            'error': str(exc),
        }
        write_result(args.output, fallback)
        return 1
    return 1 if result['status'] == 'ERROR' else 0





def solve(data,time_limit=3600):
    if data.get('weather_contingencies',{}).get('encoding')=='distinct_distribution_weather_v1':
        import sys
        from storm_scenarios import weather_native
        return weather_native(data,sys.modules[__name__],budget=time_limit)
    d=validate_instance(data)
    model,V=build_model(d)
    model.Params.TimeLimit=3600
    model.Params.Threads=2
    model.Params.FeasibilityTol=1e-8
    model.Params.NumericFocus=2
    model.optimize()
    physical={'passed':False,'reason':'no incumbent'}
    if model.SolCount:
        endpoints=0.0;global_balance=0.0;active_voltage=0.0;inactive_flow=0.0
        phase_phasor={'a':1+0j,'b':cmath.exp(-2j*math.pi/3),'c':cmath.exp(-4j*math.pi/3)}
        for s in d['S']:
            for e in d['E']:
                i,j=d['head'][e],d['tail'][e]
                for k in d['phase_e'][e]:
                    endpoints=max(endpoints,abs(V['p'][(s,e,i,k)].X+V['p'][(s,e,j,k)].X),
                                  abs(V['q'][(s,e,i,k)].X+V['q'][(s,e,j,k)].X))
                    if V['z'][(s,e)].X>.5:
                        # Independently evaluate diag(S Z^H + Z S^H).
                        drop=0j
                        for k2 in d['phase_e'][e]:
                            power=complex(V['p'][(s,e,i,k2)].X,V['q'][(s,e,i,k2)].X)
                            S_entry=phase_phasor[k]/phase_phasor[k2]*power
                            z=complex(d['R'][(e,k,k2)],d['X'][(e,k,k2)])
                            drop+=S_entry*z.conjugate()+z*S_entry.conjugate()
                        active_voltage=max(active_voltage,abs(V['v'][(s,i,k)].X-V['v'][(s,j,k)].X-drop.real))
                    else:
                        inactive_flow=max(inactive_flow,*[abs(V[f][(s,e,end,k)].X) for f in ['p','q'] for end in [i,j]])
            for k in PHASES:
                generation=sum(V['gp'][(s,l,k)].X for l in d['U'] if k in d['phase_l'][l])
                delivered=sum(V['dp'][(s,i,k)].X for i in d['N'] if k in d['phase_i'][i])
                global_balance=max(global_balance,abs(generation-delivered))
        worst=max(endpoints,global_balance,active_voltage,inactive_flow)
        physical={'passed':worst<=1e-5,'tolerance':1e-5,'endpoint_conservation_error':endpoints,
                  'global_real_power_balance_error':global_balance,'active_voltage_drop_error':active_voltage,
                  'inactive_flow_error':inactive_flow,'worst_error':worst}
    full=_validation.audit_gurobi_model(model) if model.SolCount else None
    if full is not None:
        full['physical_check']=physical
        full['passed']=full['passed'] and physical['passed']
    return {'status':'validation_failed' if full is not None and not full['passed'] else {2:'optimal',3:'infeasible',9:'time_limit'}.get(model.Status,str(model.Status)),
            'decision_values':{v.VarName:v.X for v in model.getVars()} if model.SolCount else {},
            'objective':model.ObjVal if model.SolCount else None,'bound':model.ObjBound if model.SolCount else None,
            'gap':model.MIPGap if model.SolCount else None,'solution_count':model.SolCount,'validation':full}


if __name__ == '__main__':
    raise SystemExit(main())

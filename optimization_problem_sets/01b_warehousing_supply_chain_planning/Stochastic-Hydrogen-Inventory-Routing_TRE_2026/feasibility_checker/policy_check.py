"""Check submitted policies. Without a private oracle, only observable constraints can be certified."""
from fractions import Fraction as Q
import hashlib
import json
import math
import os
from pathlib import Path
import sys

class Unsupported(Exception):
    def __init__(self, message, **details):
        super().__init__(message)
        self.details = details

class Infeasible(ValueError):
    """An identified decision contradicts a mathematical constraint."""

def need(ok, message):
    if not ok:
        raise ValueError(message)

def support(ok, why):
    if not ok:
        raise Unsupported(why)

def fraction(x):
    if isinstance(x, dict):
        need(x.keys() <= {"fraction", "decimal"} and "fraction" in x, "Expected a rational decision")
        q = fraction(x["fraction"])
        if "decimal" in x:
            need(close(q, x["decimal"]), "Conflicting fraction and decimal fields")
        return q
    need(type(x) in (int, float, str), "Expected a number")
    return Q(str(x))

def close(x, y):
    return type(y) in (int, float) and math.isfinite(y) and math.isclose(float(x), y, rel_tol=2e-9, abs_tol=2e-9)

def check_fields(v, required, allowed=()):
    missing = sorted(required - v.keys())
    extra = sorted(v.keys() - (required | set(allowed)))
    if missing or extra:
        def describe(fields):
            return ", ".join(str(k)[:100] for k in fields[:12]) or "none"
        raise Unsupported(
            f"Unrecognized policy representation. Missing ({len(missing)}): {describe(missing)}. "
            f"Unexpected ({len(extra)}): {describe(extra)}.",
            missing=missing[:30], unexpected=extra[:30], missing_count=len(missing),
            unexpected_count=len(extra), required=sorted(required), optional=sorted(allowed))

def number(q):
    return {"fraction": str(q), "decimal": float(q)}

def exact(q):
    return {"value": str(q), "value_decimal": float(q)}

def compare(x, y):
    if type(x) is dict:
        need(type(y) is dict and x.keys() == y.keys(), "Wrong evaluation fields")
        for field in x:
            compare(x[field], y[field])
    elif type(x) is list:
        need(type(y) is list and len(x) == len(y), "Wrong evaluation shape")
        for a, b in zip(x, y):
            compare(a, b)
    elif type(x) is float:
        need(close(x, y), "Incorrect reported evaluation")
    else:
        need(type(x) is type(y) and x == y, "Incorrect reported evaluation")

def public_check(instance, solution, row, scratch):
    if not __debug__:
        raise RuntimeError("Enable assertions for this verifier")
    d = json.loads(instance.read_bytes())
    case = d.get("case", d.get("id", d.get("instance_id")))
    if row.get("instance_id") is not None:
        need(row["instance_id"] == case, "Wrong instance identifier")
    if "instance_sha256" in row:
        need(hashlib.sha256(instance.read_bytes()).hexdigest() == row["instance_sha256"], "Input identity mismatch")
    v = row.get("variables")
    need(isinstance(v, dict) and v and any(x is not None for x in v.values()), "Missing decisions")
    support(not (row.keys() & {"actions", "decisions", "decision_values", "policy"}), "Multiple policy representations")
    scope, value, objective = evaluate(d, v, instance, solution, scratch)
    submitted = row.get("reference_evaluation")
    claim = row.get("objective_value")
    if submitted is not None and not isinstance(submitted, dict):
        return dict(passed=False, feasible=True, state="incorrect_evaluation",
                    reason="Invalid reference evaluation", objective_verified=False)
    supplied = submitted.get("value") if submitted else None
    try:
        if value is not None and supplied is not None:
            compare(value, supplied)
        if objective is not None and claim is not None:
            need(close(objective, claim), "Incorrect objective value")
    except ValueError as exc:
        return dict(passed=False, feasible=True, state="incorrect_evaluation", check_completed=True,
                    reason=str(exc), verification_scope=scope, objective_verified=False,
                    objective_value=objective)
    if (value is None and supplied is not None) or (objective is None and claim is not None):
        return dict(passed=None, feasible=True, state="evaluation_unavailable", check_completed=False,
                    reason="Policy feasibility verified. An objective claim cannot be certified for this input.",
                    verification_scope=scope, objective_verified=False)
    return dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)

def _first_day(d,v,stock,cap,expected):
    """Check submitted actions before comparing them with the decision rule."""
    row=v['first_day'];n=d['n'];C=d['truck_capacity']
    check_fields(row,{'a','b'})
    a,b=row['a'],row['b']
    support(type(a) is list and type(b) is list and len(a)==n+1 and len(b)==n,
            'Expected a supplier sale and one quantity and truck count per station')
    a=list(map(fraction,a));b=list(map(fraction,b))
    if any(x<0 for x in a) or any(x<0 or x.denominator!=1 for x in b):
        raise Infeasible('Day 1 violates nonnegativity or integer truck assignments (5)-(6)')
    if sum(a)>d['initial_supplier'] or sum(b)>d['fleet']:
        raise Infeasible('Day 1 exceeds supplier stock or fleet (1),(4)')
    for j in range(n):
        if stock[j]+a[j+1]>cap[j] or a[j+1]>C*b[j]:
            raise Infeasible(f'Day 1 station {j} violates storage or truck capacity (2)-(3)')
    support(a==expected and b==[int(bool(x)) for x in expected[1:]],
            'Submitted day 1 differs from the stated decision rule')


def _score_policy(d,v,stock,cap):
    check_fields(v,{'type','external_sale','rule','score','scarce_score','score_selection','first_day'},
                 {'shadow_price','spread','scarcity_adjustment'})
    n=d['n'];C=d['truck_capacity'];q=d['fleet'];limit=C*q
    rule=(f'Ship L=min(supplier_stock,{limit}) units with ceil(L/{C}) trucks to distinct sites. '
          'Maximize the sum over served sites of score[site][opening_stock][units_sent], respecting storage and truck capacity. '
          'Keep unused supplier stock. If nonintegral state, incompatible remainder, supplier stock below '
          f'{min(d["supply"])} or insufficient sites with {C} free units, sell all and dispatch none.')
    selection=(f'Use scarce_score if supplier stock < {limit}. Compatible remainders modulo 6 are 0 and 3. '
               'Rank by descending full-load score then ascending site index. For ties prefer fewer partial trucks outside '
               'the full-load prefix (prefix length = trucks minus outside count), then cuts 1+1+1, 2+1, 3, '
               'larger outside cuts first, earliest ranks for larger cuts first.')
    support(C==6 and v['rule']==rule and v['score_selection']==selection and v['external_sale']==0,
            'Expected bounded full or partial shipments with an explicit sell-all fallback')
    for field in ('score','scarce_score'):
        table=v[field]
        support(isinstance(table,list) and len(table)==n,'Expected one score matrix per site')
        for j,rows in enumerate(table):
            support(isinstance(rows,list) and len(rows)>cap[j] and all(
                isinstance(row,list) and len(row)==C+1 and all(type(x) in (int,float) and math.isfinite(x)
                for x in row) for row in rows),f'Incomplete or nonfinite {field} at site {j}')
    # The fallback covers every state outside this decision domain. Otherwise
    # ceil(L/C) distinct sites with room for C suffice for an allocation of L:
    # fill all but the last truck, then send the remainder. Any maximizer
    # over this nonempty finite constrained set obeys (1)-(6), ties included.
    opening=d['initial_supplier']
    slots=[j for j in range(n) if cap[j]-stock[j]>=C]
    support(opening>=limit and opening%C in (0,3) and len(slots)>=q and min(d['supply'])<=opening,
            'The opening decisions need a partial-load or fallback comparison')
    slots.sort(key=lambda j:(-v['score'][j][stock[j]][C],j))
    first=[0]*(n+1)
    for j in slots[:q]:first[j+1]=C
    _first_day(d,v,stock,cap,first)
    return 'Day 1 and both complete score tables. Every feasible allocation and the explicit sell-all fallback satisfy (1)-(6).'


def _mixed_policy(d,v,stock,cap):
    keys={'rank_by_stock_then_site','rank_for_five','scarce_rank_by_stock_then_site','scarce_rank_for_five'}
    check_fields(v,keys|{'policy','rule','table_selection','reserve','first_day'})
    rule=('Use zero-based site i, table row floor(x[i+1]), column i. Select sites with room for 6 in ascending '
          'rank_by_stock_then_site order until min(fleet,floor(x[0]/6)) or exhausted. Plan one 6-unit truck per selected site. '
          'If at least two trucks selected, fleet not exhausted and exactly 3 units left, tentatively remove the last two '
          'selections. Among sites not retained with room for 5 choose three by ascending rank_for_five, sending one '
          '5-unit truck each. If fewer than three available revert to original plan. Sell remaining supplier stock above reserve.')
    selection=('When supplier opening stock is below fleet times truck capacity use the scarce tables in place of both regular '
               'tables. For fractional inventory check actual room before each selection.')
    support(d['truck_capacity']==6 and v['rule']==rule and v['table_selection']==selection and fraction(v['reserve'])>=0,
            'Expected stock-ranked 6/5 loads with actual room checks and nonnegative reserve')
    n=d['n'];q=d['fleet'];opening=d['initial_supplier']
    for key in keys:
        matrix=v[key];size=5 if 'five' in key else 6
        support(isinstance(matrix,list) and len(matrix)>max(cap) and all(isinstance(row,list) and len(row)==n for row in matrix),
                'Incomplete stock-by-site ranks in '+key)
        ranks=set()
        for t,row in enumerate(matrix):
            for j,r in enumerate(row):
                if t+size<=cap[j]:
                    support(type(r) is int and r not in ranks,'Missing or ambiguous eligible ranks in '+key)
                    ranks.add(r)
    # The substitution spends exactly 3*5-2*6 = 3 extra units and needs
    # one extra truck. Both are explicitly reserved by the branch guard.
    prefix='scarce_' if opening<6*q else ''
    def order(field,size,exclude):
        matrix=v[prefix+field]
        return sorted((j for j in range(n) if cap[j]-stock[j]>=size and j not in exclude),
                      key=lambda j:matrix[stock[j]][j])
    full=order('rank_by_stock_then_site',6,set())[:min(q,opening//6)]
    partial=[]
    if 2<=len(full)<q and opening-6*len(full)==3:
        others=order('rank_for_five',5,set(full[:-2]))
        if len(others)>=3:full,partial=full[:-2],others[:3]
    first=[0]*(n+1)
    for j in full:first[j+1]=6
    for j in partial:first[j+1]=5
    first[0]=max(0,opening-sum(first)-fraction(v['reserve']))
    _first_day(d,v,stock,cap,first)
    return 'Day 1 replay, all four stock rank tables and guarded 2-for-3 replacements satisfy (1)-(6) for every stock vector.'


def _lookup_policy(d,v,stock,cap):
    check_fields(v,{'phase_count','station_group','rule'})
    rule=v['rule']
    expected={'name':'inventory_lookup','group_index_base':0,
              'active_groups':'first min(fleet,floor(opening_supplier_stock/truck_capacity)) groups in increasing group index',
              'table_selection':'first table with group index < end_exclusive',
              'state_index':'mixed radix integer (radices are station capacities) with opening inventories as digits in ascending slot order, slot 0 most significant',
              'action':'digit at zero-based state_index: 0 idle, k>0 dispatch one truck to slot k-1 with min(truck_capacity,station_capacity-opening_inventory) units',
              'external_sale':'all opening stock remaining after dispatch'}
    check_fields(rule,set(expected)|{'tables','slot_by_station'})
    support(type(v['phase_count']) is int and v['phase_count']==1 and all(rule[k]==val for k,val in expected.items()),
            'Unrecognized inventory indexing, dispatch or external sale rule')
    n=d['n'];q=d['fleet'];groups=v['station_group'];slots=rule['slot_by_station']
    support(type(groups) is list and type(slots) is list and len(groups)==len(slots)==n and q<=n,
            'Need one group and one slot per station')
    table_by_group=[];start=0
    for table in rule['tables']:
        check_fields(table,{'end_exclusive','radices','actions'})
        end=table['end_exclusive'];rad=table['radices'];actions=table['actions']
        support(type(end) is int and start<end<=q and isinstance(rad,list) and 1<=len(rad)<=9
                and all(type(x) is int and x>0 for x in rad),'Invalid inventory table range or radices')
        support(isinstance(actions,str) and len(actions)==math.prod(rad)
                and set(actions)<=set('0123456789'[:1+len(rad)]),'Incomplete inventory action table or unknown destination')
        table_by_group.extend([rad]*(end-start));start=end
    support(start==q,'Inventory action tables do not cover all active groups')
    used=[0]*q
    for j,(g,k) in enumerate(zip(groups,slots)):
        support(type(g) is int and 0<=g<q and type(k) is int and 0<=k<len(table_by_group[g])
                and not (used[g]>>k)&1 and table_by_group[g][k]==cap[j],f'Invalid slot or radix at station {j}')
        used[g]|=1<<k
    support(all(mask==(1<<len(rad))-1 for mask,rad in zip(used,table_by_group)),'Unassigned station slot')
    # A radix U_i excludes U_i itself. Since every realized demand is a
    # positive integer and deliveries never exceed free space, all next
    # opening inventories lie in [0,U_i-1] by induction.
    cols=d['column_data']
    support(all(x<u for x,u in zip(stock,cap)) and min(cols['low_demand'])>0 and min(cols['high_demand'])>0,
            'Cannot exclude a full opening station from the mixed-radix state domain')
    return (f'{q} disjoint groups and every mixed-radix action verified. Positive demand closes the index domain. '
            'At most one capacity-limited delivery per active group and sale of the residual satisfy (1)-(6).')


def _dispatch_policy(d,v):
    cols=d.get('column_data')
    support(isinstance(cols,dict),'Dispatch policies require the original station columns')
    n=d['n']
    for key in ('initial_stock','inventory_capacity','low_demand','high_demand','p_low_eighths'):
        values=cols[key]
        need(type(values) is list and len(values)==n and all(type(x) is int and x>=0 for x in values),
             'Invalid inventory or demand column '+key)
    cap=cols['inventory_capacity'];stock=cols['initial_stock']
    need(all(0<=x<=u and u>0 for x,u in zip(stock,cap)) and max(cols['p_low_eighths'])<=8
         and all(type(d[k]) is int for k in ('initial_supplier','supplier_capacity','truck_capacity'))
         and 0<=d['initial_supplier']<=d['supplier_capacity']
         and all(type(x) is int and x>=0 for x in d['supply']),'Invalid initial state, demand law or supply')
    if v.get('type')=='stationary_priority':
        scope=_score_policy(d,v,stock,cap)
    elif v.get('policy')=='stationary_mixed_load_priority':
        scope=_mixed_policy(d,v,stock,cap)
    else:
        scope=_lookup_policy(d,v,stock,cap)
    return scope,None,None


def evaluate(d, v, instance, solution, scratch):
    import numpy as np
    alternative=(v.get('type')=='stationary_priority' or v.get('policy')=='stationary_mixed_load_priority'
                 or isinstance(v.get('rule'),dict) and v['rule'].get('name')=='inventory_lookup')
    n = d["n"]
    need(type(n) is int and 0 < n and type(d["fleet"]) is int and d["fleet"]>0 and d["truck_capacity"] > 0, "Incompatible fleet or station count")
    need(d["supplier_capacity"] > 0 and min(d["supply"]) >= 0, "Invalid supply")
    if alternative:
        return _dispatch_policy(d,v)
    check_fields(v, {"phase_count", "station_group"}, {"rule"})
    support(type(v["phase_count"]) is int and v["phase_count"] == 3 and v["station_group"] == "rank modulo 3 (zero-based)",
            "Supply a rank-modulo-three cyclic dispatch policy")
    if "column_data" in d:
        names = ("distance_numerator", "inventory_capacity", "initial_stock", "low_demand", "high_demand", "p_low_eighths")
        raw = d["column_data"]
        need(raw.keys() == set(names), "Incomplete station table")
        for key in names:
            a = np.asarray(raw[key])
            need(a.dtype.kind in "iu" and a.shape == (n,) and a.min() >= 0 and
                 a.max() <= (2147483647 if key == names[0] else 255), "Invalid station data")
        cols = {key: np.asarray(raw[key], dtype=np.int32 if key == names[0] else np.uint8) for key in names}
        filename = d["columns"]
        need(Path(filename).name == filename and filename.endswith(".npz"), "Invalid station file name")
        archive = scratch / filename
        np.savez_compressed(archive, **cols)
        archive_hash = hashlib.sha256(archive.read_bytes()).hexdigest()
        if archive_hash != d["column_sha256"]:
            # The public JSON binds every entry. ZIP compression varies across
            # implementations. Authenticate the JSON, check the reconstructed
            # columns, then bind the local dispatch verifier to its own archive.
            from check_feasibility import CASES
            need(hashlib.sha256(instance.read_bytes()).hexdigest() in
                 {CASES[t][2] for t in ("small", "medium", "large")},
                 "Unregistered station data")
            with np.load(archive, allow_pickle=False) as z:
                need(set(z.files) == set(cols) and all(z[key].dtype == v.dtype and
                     np.array_equal(z[key], v) for key, v in cols.items()), "Station data changed")
            d = dict(d, column_sha256=archive_hash)
        instance = scratch / "instance.json"
    else:
        name = d["columns"]
        need(Path(name).name == name and name.endswith(".npz"), "Invalid station file")
        fp = instance.with_name(name)
        expected = d.get("column_sha256", d.get("array_sha256"))
        if expected:
            need(hashlib.sha256(fp.read_bytes()).hexdigest() == expected, "Station checksum mismatch")
        with np.load(fp, allow_pickle=False) as z:
            cols = {key: z[key] for key in z.files}
    levels, initial = cols["inventory_capacity"], cols["initial_stock"]
    need(levels.shape == initial.shape == (n,) and np.all((0 <= initial) & (initial <= levels)) and
         np.all(levels > 0), "Invalid storage or opening inventory")
    if "demand_weight" in cols:
        dem, weight = cols["demand"], cols["demand_weight"]
        need(dem.shape == weight.shape and dem.shape[0] == n and np.all(dem >= 0)
             and np.all(weight >= 0) and np.all(weight.sum(axis=1) > 0), "Invalid demand support")
        # In each phase, visit the eligible ranks in ascending order until
        # min(fleet,floor(stock/truck_capacity)) stops. Unserved ranks need
        # no truck. Incoming inventory overflow is sold externally.
        # Deliver min(truck_capacity, free_space) per stop and sell the remainder.
        need(0 <= d["initial_supplier"] <= d["supplier_capacity"], "Invalid initial supplier stock")
        return "Cyclic replenishment, pathwise truck, fleet, supply and storage limits", None, None
    from compute import compute
    val, _, _ = compute(instance, d, d["id"], scratch)
    return "Cyclic dispatch and independent station Poisson equations", val, val["value_decimal"]

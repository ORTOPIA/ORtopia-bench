"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0184-DFF-NORTHLAKE-399W') != 'P0184-DFF-NORTHLAKE-399W':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        import hashlib
        for name, key in [('supply/coefficients.json', '_supply'), ('menu/week-index.json', '_weeks'), ('menu/menu-v1.bin.gz', '_menu')]:
            if key == '_supply':
                source = model['model_inputs']['supply']
                assert source in ('supply/coefficients.json','supply184.json')
                name = source
            file = instance.parent / name
            if not file.is_file():
                return {'passed': None, 'reason': 'Missing registered data ' + name}
            raw = file.read_bytes()
            if hashlib.sha256(raw).hexdigest() != model['input_hashes'][name]:
                return {'passed': None, 'reason': 'Mismatched coefficient digest ' + name}
            model[key] = raw if key == '_menu' else json.loads(raw)
        value = check184(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Weekly supply and demand, capacity, accounting and financial constraints', 'optimality_checked': False, 'value': score}
import gzip, io, struct, hashlib
from itertools import groupby
from operator import itemgetter
from math import fsum
from collections import Counter, defaultdict

def require(test, msg):
    if not test:
        raise Violation(msg)

class Violation(Exception):
    pass

def check184(instance, d):
    m = instance['_supply']
    index = instance['_weeks']
    T = m['weeks']
    pw = m['plants']
    dc = m['warehouse']
    fn = m['finance']
    wh = dc['id']
    item = {int(k): v for k, v in m['products'].items()}
    eqs = Counter()
    profit = []
    customers = set()
    cap = defaultdict(float)
    opened = {i: q['X0'] for i, q in pw.items()}
    warehouse = dc['Y0']
    inv = {int(j): v for j, v in dc['H0_packs_by_upc'].items()}
    lb = {j: v['lb_per_pack'] for j, v in item.items()}
    byfam = defaultdict(list)
    for j, v in item.items():
        byfam[v['family']].append(j)
    rec = struct.Struct('<HQHIIQ')
    largest = 0

    def row(n, gap, label=''):
        nonlocal largest
        eqs[n] += 1
        if gap > 1e-06:
            raise Violation(f'row {n} week {t} {label} residual {gap:.12g}')
        if gap > largest:
            largest = gap
    require(isinstance(d, dict) and all((type(a) in (int, float) and math.isfinite(a) and (a >= 0) for a in d.values())), 'nonnegative numeric decisions')
    looked_up = 0

    def get(key):
        nonlocal looked_up
        looked_up += 1
        return d.pop(key, 0)

    def bit(key):
        value = get(key)
        require(value in (0, 1), 'binary domain ' + key)
        return value
    cash = {f'w[{k}]': get(f'w[{k}]') for k in range(T + 1)}
    spend = {f'Nc[{k}]': get(f'Nc[{k}]') for k in range(T)}
    with io.BytesIO(instance['_menu']) as binary:
        for t, frame in enumerate(index['weeks'], 1):
            require(frame['week'] == t and frame['offset'] == binary.tell(), 'week alignment')
            z = gzip.decompress(binary.getbuffer()[binary.tell():binary.seek(frame['bytes'], 1)])
            require(hashlib.sha256(z).hexdigest() == frame['uncompressed_sha256'] and len(z) == rec.size * frame['rows'], 'menu mismatch')
            out = defaultdict(float)
            stores = defaultdict(float)
            for j, offers in groupby(rec.iter_unpack(z), itemgetter(1)):
                price = {}
                tags = {}
                sc = item[j]['SC_usd_pack']
                for c, options in groupby(offers, itemgetter(2)):
                    shipment = get(f'S_wc[{wh},{c},{j},{t},1]')
                    out[j] += shipment
                    stores[c] += shipment * lb[j]
                    balance = 1000 * shipment
                    for week, prod, store, a, b, milli in options:
                        if week != t:
                            raise ValueError('week mismatch in menu')
                        pair = (a, b)
                        if pair not in price:
                            tag = f'{a}/{b}'
                            tags[pair] = tag
                            price[pair] = bit(f'D[{tag},{j},{t},1]')
                        missed = get(f'U[{c},{j},{tags[pair]},{t},1]')
                        selected = price[pair] * milli
                        diff = 1000 * missed - selected
                        row(9, diff)
                        balance += diff
                        if selected or missed:
                            profit.append((selected / 1000 - missed) * (a / b) - missed * sc)
                    row(10, abs(balance))
                row(8, abs(sum(price.values()) - 1))
            customers.update(stores)
            require(len(stores) <= instance['stores'], 'unexpected stores')
            for wgt in stores.values():
                row(7, wgt - dc['UF_lb_week'])
            for _ in range(instance['stores'] - len(stores)):
                row(7, -dc['UF_lb_week'])
            operating = bit(f'Y[{wh},{t}]')
            row(12, warehouse - operating)
            investment = (operating - warehouse) * dc['CO_usd']
            warehouse = operating
            costs = dc['CU_usd_week'] * operating
            volume = fsum(stores.values())
            row(14, volume - dc['OW_lb_week'] * operating)
            costs += volume * dc['outbound_usd_lb']
            incoming = defaultdict(float)
            space = 0
            for i, plant in pw.items():
                x = bit(f'X[{i},{t}]')
                row(11, opened[i] - x, i)
                investment += (x - opened[i]) * plant['CO_usd']
                opened[i] = x
                costs += x * plant['CU_usd_week']
                flow = overall = 0
                freq = dc['inbound_frequency_per_week_by_plant'][i]
                for fam, e in plant['equipment'].items():
                    g = get(f'G[{i},{fam},{t}]')
                    installs = 0
                    use = 0
                    for opt in e['options']:
                        v = bit(f"Z[{i},{opt['id']},{fam},{t}]")
                        installs += v
                        cap[i, fam] += v * opt['K_lb_week']
                        investment += v * opt['CA_usd']
                        costs += v * opt['CC_usd_week'] * (T - t + 1)
                    row(15, installs - x)
                    row(16, abs(g - cap[i, fam]))
                    for j in byfam[fam]:
                        q = get(f'Q[{i},{j},{t},1]')
                        inbound = get(f'S_pw[{i},{wh},{j},{t},1]')
                        row(2, abs(q - inbound))
                        use += lb[j] * q
                        flow += lb[j] * inbound
                        incoming[j] += inbound
                        costs += q * item[j]['MC_usd_pack'] + inbound * (lb[j] * plant['inbound_usd_lb'] + item[j]['HC_usd_pack_week'] / (2 * freq))
                    row(17, use - e['Umax'] * g)
                    overall += g * e['cCap']
                row(18, overall - plant['CapMax_lb_week'] * x)
                row(5, flow - plant['UF_lb_week'] * operating)
                space += flow / freq
            for j, prod in item.items():
                h = get(f'H[{wh},{j},{t},1]')
                row(4, abs(inv[j] + incoming[j] - out[j] - h), str(j))
                inv[j] = h
                costs += h * prod['HC_usd_pack_week']
                space += h * lb[j]
            row(13, space - operating * dc['SW_lb'])
            capital = spend[f'Nc[{t - 1}]']
            row(19, abs(capital - investment))
            available = fn['B_t_usd'][t - 1] + (cash[f'w[{t - 2}]'] * fn['IR_t'][t - 2] if t > 1 else 0)
            row(20 if t == 1 else 21, abs(capital + cash[f'w[{t - 1}]'] - available))
            profit.append(-costs)
            if len(profit) > 50000:
                profit = [fsum(profit)]
        require(t == T and binary.tell() == len(instance['_menu']) and (len(customers) == instance['stores']), 'incomplete horizon or trailing records')
        row(22, abs(cash[f'w[{T}]'] - cash[f'w[{T - 1}]'] * fn['IR_t'][T - 1]))
        profit.append(cash[f'w[{T}]'] * fn['IR_t'][T])
    require(looked_up == instance['native_variables'], 'incomplete columns')
    require(sum(eqs.values()) == instance['explicit_linear_constraints'], 'incomplete rows')
    require(not d, 'unknown decision variables')
    return fsum(profit)

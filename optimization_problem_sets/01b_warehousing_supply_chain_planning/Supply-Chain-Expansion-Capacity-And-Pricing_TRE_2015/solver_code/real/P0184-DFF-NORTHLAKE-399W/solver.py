import os
import sys
import time

START = time.monotonic()
for thread_var in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[thread_var] = '2'

import gzip
import hashlib
import json
import traceback
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix
try:
    from highspy import Highs
except ImportError:
    from scipy.optimize._highspy._core import _Highs as Highs

INF = float('inf')
MENU_DTYPE = np.dtype([('week','<u2'), ('upc','<u8'), ('store','<u2'), ('num','<u4'), ('den','<u4'), ('qty','<u8')])


def log(*args):
    print(f'{time.monotonic()-START:7.1f}', *args, file=sys.stderr, flush=True)


class Matrix:
    def __init__(self):
        self.cost = []
        self.upper = []
        self.lower = []
        self.integer = []
        self.rows = []
        self.cols = []
        self.values = []
        self.left = []
        self.right = []
        self.start = []

    def var(self, cost=0., ub=INF, lb=0., binary=False, start=0.):
        idx = len(self.cost)
        self.cost.append(cost)
        self.upper.append(min(1., ub) if binary else ub)
        self.lower.append(lb)
        if binary:
            self.integer.append(idx)
        self.start.append(start)
        return idx

    def row(self, terms, ub=INF, lb=-INF):
        idx = len(self.left)
        self.left.append(lb)
        self.right.append(ub)
        for col, value in terms:
            if value:
                self.rows.append(idx)
                self.cols.append(col)
                self.values.append(value)
        return idx

    def eq(self, terms, rhs=0.):
        return self.row(terms, rhs, rhs)

    def solve(self, seconds, *, start=False, ipm=False, gap=0.0002, verbose=False):
        if not self.cost or seconds <= 0:
            return None, None, None
        matrix = coo_matrix((self.values, (self.rows, self.cols)), shape=(len(self.left), len(self.cost))).tocsr()
        opt = Highs()
        opt.setOptionValue('output_flag', verbose)
        opt.setOptionValue('threads', 2)
        opt.setOptionValue('time_limit', max(0.02, seconds))
        opt.setOptionValue('dual_feasibility_tolerance', 1.e-8)
        opt.setOptionValue('primal_feasibility_tolerance', 1.e-8)
        opt.setOptionValue('mip_feasibility_tolerance', 1.e-8)
        opt.setOptionValue('mip_rel_gap', gap)
        opt.setOptionValue('mip_abs_gap', 0.04)
        opt.setOptionValue('random_seed', 142)
        if ipm and not self.integer:
            opt.setOptionValue('solver', 'ipm')
        f64 = lambda values: np.asarray(values, dtype=np.float64)
        i32 = lambda values: np.asarray(values, dtype=np.int32)
        opt.addCols(len(self.cost), f64(self.cost), f64(self.lower), f64(self.upper), 0,
                    np.zeros(len(self.cost)+1, dtype=np.int32), i32([]), f64([]))
        opt.addRows(len(self.left), f64(self.left), f64(self.right), matrix.nnz, matrix.indptr, matrix.indices, matrix.data)
        if self.integer:
            opt.changeColsIntegrality(len(self.integer), i32(self.integer), np.ones(len(self.integer), dtype=np.uint8))
        if start:
            opt.setSolution(len(self.cost), np.arange(len(self.cost), dtype=np.int32), f64(self.start))
        opt.run()
        result = opt.getSolution()
        info = opt.getInfo()
        if not result.value_valid or info.primal_solution_status != 2:
            return None, None, info
        if self.integer and (info.max_integrality_violation > 5.e-7 or np.max(np.abs(np.asarray(result.col_value)[self.integer] - np.rint(np.asarray(result.col_value)[self.integer]))) > 5.e-7):
            return None, None, info
        return f64(result.col_value), f64(result.row_dual) if result.dual_valid else None, info


def upper_hull(xx, yy):
    vertices = []
    for xval, yval in sorted(zip(xx, yy)):
        if vertices and xval == vertices[-1][0]:
            if yval <= vertices[-1][1]:
                continue
            vertices.pop()
        while len(vertices) >= 2:
            xa, ya = vertices[-2]
            xb, yb = vertices[-1]
            if (yb-ya)*(xval-xb) > (yval-yb)*(xb-xa)+1.e-10:
                break
            vertices.pop()
        vertices.append((xval, yval))
    xx, yy = np.asarray(vertices).T
    lengths = np.diff(xx)
    return lengths, np.diff(yy) / lengths


class Demand:
    def __init__(self, key, packs, weight, price, short, outbound):
        self.key = key
        self.cap = packs * weight
        self.prices = price
        self.slope = (price + short) / weight - outbound
        self.baseline = int(np.argmin(packs))
        self.loss = (packs - packs[self.baseline]) * short
        self.constant = short * packs[self.baseline]
        slopes = self.slope
        caps = self.cap
        losses = self.loss
        options = []
        for pick in range(len(packs)):
            mask = (caps >= caps[pick]) & (losses <= losses[pick] + 1.e-10) & (slopes*caps[pick]-losses >= slopes[pick]*caps[pick]-losses[pick]-1.e-10)
            mask[pick] = False
            mask[:pick] &= (caps[:pick] > caps[pick]) | (losses[:pick] < losses[pick]-1.e-10) | (slopes[:pick] > slopes[pick]+1.e-10)
            if not mask.any():
                options.append(pick)
        self.options = np.array(options, dtype=np.int32)
        self.length, self.rate = upper_hull(np.r_[0., caps], np.r_[0., slopes*caps-losses])


class Case:
    def __init__(self, path):
        self.raw = Path(path).read_bytes()
        self.instance = json.loads(self.raw)
        root = Path(path).parent
        links = self.instance['model_inputs']
        supply = json.loads((root / links['supply']).read_text())
        self.scope = np.array(json.loads((root / links['scope']).read_text()), dtype=np.int64)
        menu = json.loads((root / links['week_index']).read_text())
        self.menu_path = (root / links['week_index']).parent / menu['data_file']
        self.week_index = menu['weeks']
        self.T = len(self.week_index)
        self.M = len(self.scope)
        self.products = [supply['products'][str(upc)] for upc in self.scope]
        self.weight = np.array([entry['lb_per_pack'] for entry in self.products])
        self.prod_cost = np.array([entry['MC_usd_pack'] for entry in self.products])
        self.hold = np.array([entry['HC_usd_pack_week'] for entry in self.products])
        self.short = np.array([entry['SC_usd_pack'] for entry in self.products])
        self.family = [entry['family'] for entry in self.products]
        self.wh = supply['warehouse']
        self.whname = self.wh['id']
        self.plants = supply['plants']
        self.names = list(self.plants)
        self.rates = np.array([self.plants[name]['inbound_usd_lb'] for name in self.names])
        self.freq = np.array([self.wh['inbound_frequency_per_week_by_plant'][name] for name in self.names], dtype=float)
        self.init_stock = np.array([self.wh['H0_packs_by_upc'][str(upc)] for upc in self.scope])*self.weight
        self.in_cost = self.prod_cost[None,:]/self.weight + self.rates[:,None] + self.hold[None,:]/self.weight/(2*self.freq[:,None])
        self.out = self.wh['outbound_usd_lb']
        self.budget = np.asarray(supply['finance']['B_t_usd'], dtype=float)
        self.interest = np.asarray(supply['finance']['IR_t'], dtype=float)
        self.final_value = np.r_[np.cumprod(self.interest[::-1])[::-1], 1.]
        self.proc = [(pid, name, fam, spec) for pid, name in enumerate(self.names) for fam, spec in self.plants[name]['equipment'].items()]
        self.plant_proc = [[k for k, data in enumerate(self.proc) if data[0]==pid] for pid in range(len(self.names))]
        self.prod_proc = [[k for k, data in enumerate(self.proc) if data[2]==fam] for fam in self.family]
        self.families = sorted(set(self.family))
        self.fam_proc = {fam: sorted([k for k, d in enumerate(self.proc) if d[2] == fam], key=lambda k:self.rates[self.proc[k][0]]) for fam in self.families}
        self.fam_prod = {fam: [m for m, prod_fam in enumerate(self.family) if prod_fam==fam] for fam in self.families}
        self.offset = 0.
        self.dem = []
        self.store_dem = []
        for wk, records in self.read_menu():
            active = {}
            special = {}
            if len(records):
                cuts = np.r_[0, np.flatnonzero(records['upc'][1:] != records['upc'][:-1])+1, len(records)]
                skus = np.searchsorted(self.scope, records['upc'][cuts[:-1]])
                sku_each = np.repeat(skus,np.diff(cuts))
                maxima = np.zeros((self.M,int(records['store'].max())+1))
                np.maximum.at(maxima,(sku_each,records['store']),records['qty']*self.weight[sku_each]/1000.)
                constrained = np.flatnonzero(maxima.sum(axis=0)>self.wh['UF_lb_week']+1.e-9)
                for m, lo, hi in zip(skus.tolist(), cuts[:-1], cuts[1:]):
                    key, inverse = self.option_keys(records[lo:hi])
                    qty = np.bincount(inverse, weights=records['qty'][lo:hi])/1000
                    price = (key >> np.uint64(32)).astype(float) / (key & np.uint64(0xffffffff))
                    active[m] = Demand(key, qty, self.weight[m], price, self.short[m], self.out)
                    stores = constrained[maxima[m,constrained]>0.]
                    if len(stores):
                        groups = {}
                        pool = active[m].cap.copy()
                        for store in stores:
                            mask = records['store'][lo:hi]==store
                            mass = np.bincount(inverse[mask],weights=records['qty'][lo:hi][mask],minlength=len(key))*self.weight[m]/1000.
                            groups[int(store)] = mass
                            pool -= mass
                        groups[-1] = np.maximum(pool,0.)
                        special[m] = groups
                    self.offset += active[m].constant
            self.dem.append(active)
            self.store_dem.append(special)
        self.build_spot()

    @staticmethod
    def option_keys(records):
        encoded = (records['num'].astype(np.uint64) << np.uint64(32)) | records['den']
        return np.unique(encoded, return_inverse=True)

    def read_menu(self):
        with self.menu_path.open('rb') as source:
            for index in self.week_index:
                source.seek(index['offset'])
                raw = gzip.decompress(source.read(index['bytes']))
                yield index['week']-1, np.frombuffer(raw, dtype=MENU_DTYPE)

    def build_spot(self):
        self.spot = {}
        self.premium = {}
        for fam, procs in self.fam_proc.items():
            cheap = self.proc[procs[0]][0]
            dear = self.proc[procs[-1]][0]
            products = self.fam_prod[fam]
            self.premium[fam] = float(np.median((self.in_cost[dear]-self.in_cost[cheap])[products]))
            rows = []
            for demand in self.dem:
                lengths, rates = [], []
                for m in products:
                    if m in demand:
                        lengths.extend(demand[m].length)
                        rates.extend(demand[m].rate - self.in_cost[cheap,m])
                lengths, rates = np.asarray(lengths), np.asarray(rates)
                order = np.argsort(-rates)
                order = order[rates[order]>1.e-9]
                lengths, rates = lengths[order], rates[order]
                rows.append((np.r_[0., np.cumsum(lengths)], np.r_[rates, 0.], np.r_[0., np.cumsum(lengths*rates)]))
            self.spot[fam] = rows

    def accounting(self, install, openings):
        increments = np.zeros_like(install, dtype=float)
        upkeep = 0.
        prior = np.array([self.plants[name]['X0'] for name in self.names]+[self.wh['Y0']])
        configs = list(self.plants.values()) + [self.wh]
        opening_cost = np.array([entry['CO_usd'] for entry in configs])
        upkeep_cost = np.array([entry['CU_usd_week'] for entry in configs])
        spending = np.zeros(self.T)
        cash = np.zeros(self.T+1)
        for wk in range(self.T):
            spending[wk] = (openings[wk] - prior) @ opening_cost
            upkeep += openings[wk] @ upkeep_cost
            prior = openings[wk]
            for proc, (_, _, _, config) in enumerate(self.proc):
                pick = install[wk, proc]
                if pick >= 0:
                    opt = config['options'][pick]
                    spending[wk] += opt['CA_usd']
                    upkeep += opt['CC_usd_week']*(self.T-wk)
                    increments[wk,proc] = opt['K_lb_week']
            available = self.budget[wk] + (cash[wk-1]*self.interest[wk-1] if wk else 0.)
            cash[wk] = available - spending[wk]
        cash[-1] = cash[-2]*self.interest[-2]
        return spending, cash, np.cumsum(increments, axis=0), upkeep

    def empty(self):
        return (np.full((self.T,len(self.proc)), -1, dtype=int),
                np.tile([entry['X0'] for entry in self.plants.values()]+[self.wh['Y0']], (self.T,1)))


def usable_time(deadline, cap=INF):
    return min(cap, deadline - time.monotonic())


class CapitalSearch:
    def __init__(self, case):
        self.case = case
        self.available = np.cumsum(case.budget[:-1]*case.final_value[:case.T])
        self.open_cost = np.array([plant['CO_usd'] for plant in case.plants.values()]+[case.wh['CO_usd']])
        self.maint = np.array([plant['CU_usd_week'] for plant in case.plants.values()]+[case.wh['CU_usd_week']])
        self.max_plant = np.array([plant['CapMax_lb_week'] for plant in case.plants.values()])
        self.first = next((week for week,row in enumerate(case.dem) if row),0)
        self.weeks = np.arange(case.T)
        self.cache = {fam:{} for fam in case.families}
        self.rng = np.random.default_rng(2590)

    def state(self, fam, cap_tuple):
        cached = self.cache[fam].get(cap_tuple)
        if cached is not None:
            return cached
        case = self.case
        premium = case.premium[fam]
        main, *secondary = cap_tuple
        extra = secondary[0] if secondary else 0.
        values = np.empty(case.T)
        for wk,(qty,rate,reward) in enumerate(case.spot[fam]):
            if extra:
                idx = np.searchsorted(-rate,-premium,'left')
                q = max(main,min(main+extra,qty[idx]))
            else:
                q = main
            pos = np.searchsorted(qty,q,'right')-1
            values[wk] = reward[pos]+(q-qty[pos])*rate[pos] - max(0.,q-main)*premium
        self.cache[fam][cap_tuple] = values
        return values

    def encode(self, installs):
        case = self.case
        opens = np.full(len(case.names)+1,case.T,dtype=int)
        for pid,name in enumerate(case.names):
            if case.plants[name]['X0']:
                opens[pid] = 0
        if case.wh['Y0']:
            opens[-1] = 0
        for week,proc in zip(*np.where(installs>=0)):
            pid = case.proc[proc][0]
            opens[pid] = min(opens[pid],week)
            opens[-1] = min(opens[-1],week)
        return installs,(self.weeks[:,None]>=opens[None,:]).astype(int)

    def evaluate(self, installs):
        case = self.case
        investment = self.encode(installs)
        spend,cash,capacity,maint = case.accounting(*investment)
        liquidity = self.available - np.cumsum(spend*case.final_value[:case.T])
        first_open = np.where(investment[1].any(axis=0),investment[1].argmax(axis=0),case.T)
        by_family = {}
        for fam,procs in case.fam_proc.items():
            cap = capacity[:,procs]*np.array([case.proc[proc][3]['Umax'] for proc in procs])
            cuts = np.r_[0,np.flatnonzero(np.any(cap[1:]!=cap[:-1],axis=1))+1,case.T]
            by_family[fam] = [(aa,bb,tuple(cap[aa])) for aa,bb in zip(cuts[:-1],cuts[1:])]
        value = -maint + cash[-1]*case.interest[-1]
        for fam,blocks in by_family.items():
            value += sum(self.state(fam,caps)[aa:bb].sum() for aa,bb,caps in blocks)
        return value,capacity,liquidity,first_open,by_family

    def insertion(self, installs, context, exponent=0., jitter=0., dates=None, end=None):
        case = self.case
        _,capacity,liquid,first_open,by_family = context
        final = case.final_value[:case.T]
        remaining = case.T-self.weeks
        suffix_cash = np.minimum.accumulate(liquid[::-1])[::-1]
        open_delta = np.zeros((len(first_open),case.T))
        refund = np.zeros_like(open_delta)
        for pid,wk in enumerate(first_open):
            if wk:
                open_delta[pid,:wk] = self.open_cost[pid]*final[:wk]
                if wk<case.T:
                    refund[pid,:wk] = self.open_cost[pid]*final[wk]
        possible = []
        for proc,(pid,name,fam,cfg) in enumerate(case.proc):
            procs = case.fam_proc[fam]
            index = procs.index(proc)
            for eid,option in enumerate(cfg['options']):
                increment = option['K_lb_week']
                terminal_cap = sum(capacity[-1,pp]*case.proc[pp][3]['cCap'] for pp in case.plant_proc[pid])
                if terminal_cap+increment*cfg['cCap'] > self.max_plant[pid]+1.e-9:
                    continue
                if capacity[-1,proc]*cfg['Umax'] >= max(row[0][-1] for row in case.spot[fam])+1.e-9:
                    continue
                cost = option['CA_usd']*final
                cost_open = open_delta[pid]+open_delta[-1]
                cost_refund = refund[pid]+refund[-1]
                feasible = suffix_cash >= cost+cost_open-1.e-7
                for wk in np.flatnonzero((~feasible)&(cost_refund>0)&(suffix_cash+cost_refund>=cost+cost_open-1.e-7)):
                    cash_needed = cost[wk]+cost_open[wk]
                    cash_window = liquid[wk:].copy()
                    if first_open[-1]<case.T and first_open[-1]>wk:
                        cash_window[first_open[-1]-wk:] += refund[-1,wk]
                    if first_open[pid]<case.T and first_open[pid]>wk:
                        cash_window[first_open[pid]-wk:] += refund[pid,wk]
                    feasible[wk] = np.min(cash_window)>=cash_needed-1.e-7
                feasible &= installs[:,proc]<0
                feasible[:self.first] = False
                if end is not None:
                    feasible[end:] = False
                if dates is not None:
                    feasible &= dates
                if not np.any(feasible):
                    continue
                marg = np.empty(case.T)
                for aa,bb,caps in by_family[fam]:
                    changed = list(caps)
                    changed[index] += increment*cfg['Umax']
                    marg[aa:bb] = (self.state(fam,tuple(changed))-self.state(fam,caps))[aa:bb]
                delta = np.cumsum(marg[::-1])[::-1] - cost - cost_open + cost_refund
                delta -= option['CC_usd_week']*remaining
                delta -= self.maint[pid]*np.maximum(0,first_open[pid]-self.weeks)
                delta -= self.maint[-1]*np.maximum(0,first_open[-1]-self.weeks)
                metric = delta/(option['CA_usd']/10000.)**exponent
                if jitter:
                    metric *= np.exp(jitter*self.rng.normal(0.,1.))
                metric[~feasible] = -INF
                wk = int(np.argmax(metric))
                if delta[wk]>1.e-6:
                    possible.append((metric[wk],wk,proc,eid))
        if possible:
            _,wk,proc,eid = max(possible)
            return wk,proc,eid
        return None

    def complete(self, installs, deadline, exponent=0., jitter=0., limit=40, dates=None):
        installs = installs.copy()
        ctx = self.evaluate(installs)
        for count in range(limit):
            if usable_time(deadline)<0.01:
                break
            action = self.insertion(installs,ctx,exponent,jitter,dates)
            if action is None:
                break
            wk,proc,eid = action
            installs[wk,proc] = eid
            ctx = self.evaluate(installs)
        return ctx[0],installs

    def search(self, deadline, initial=None):
        empty = self.case.empty()[0]
        best = (self.evaluate(empty)[0],empty) if initial is None else (self.evaluate(initial[0])[0],initial[0])
        alternatives = [best]
        for exponent in [0.,.35,.65,.9,1.25,.15,.5,.75]:
            if usable_time(deadline)<.2:
                break
            item = self.complete(empty,deadline,exponent)
            alternatives.append(item)
            if item[0]>best[0]:
                best = item
        turns = 0
        while usable_time(deadline)>.08 and turns<260:
            turns += 1
            ca = best if turns%4 else alternatives[int(self.rng.integers(len(alternatives)))]
            work = ca[1].copy()
            active = np.argwhere(work>=0)
            if not len(active):
                break
            if turns<=len(active):
                removed = active[turns-1:turns]
            else:
                n = min(len(active),int(self.rng.integers(1,5)))
                removed = active[self.rng.choice(len(active),size=n,replace=False)]
            work[removed[:,0],removed[:,1]] = -1
            item = self.complete(work,deadline,float(self.rng.choice([0.,.25,.5,.8])),0.065 if turns>len(active) else 0.)
            if item[0]>best[0]+1.e-5:
                best = item
            elif item[0]>best[0]-400000. and len(alternatives)<50:
                alternatives.append(item)
        log('Capital search',round(best[0]-self.case.offset,2),'from',turns,'neighborhoods')
        return self.encode(best[1])


def support(case, fam, first, last, density=1):
    procs = case.fam_proc[fam]
    premium = case.premium[fam]
    limits = []
    centers = []
    for proc in procs:
        pid, name, _, spec = case.proc[proc]
        limit = min(case.plants[name]['CapMax_lb_week']/spec['cCap'], case.plants[name]['UF_lb_week'])
        options = [entry['K_lb_week']*spec['Umax'] for entry in spec['options']]
        grid = {0., limit}
        for small in range(12):
            for large in range(9):
                val = small*options[0]+large*options[-1]
                if val <= limit:
                    grid.add(val)
        limits.append(limit)
        centers.append(sorted(grid))
    maxq = max(case.spot[fam][wk][0][-1] for wk in range(first,last))
    if len(procs)==1:
        cheap = np.sort(np.unique(np.r_[centers[0], np.linspace(0, min(limits[0],maxq), 8*density+1)]))
        dear = np.zeros(len(cheap))
    else:
        cgrid = np.sort(np.unique(np.r_[0, centers[0], np.linspace(0, min(limits[0],maxq), 9*density+1)]))
        dgrid = np.sort(np.unique(np.r_[0, centers[1], np.linspace(0, min(limits[1],maxq), 7*density+1)]))
        cgrid = cgrid[cgrid<=1.001*maxq]
        dgrid = dgrid[dgrid<=1.001*maxq]
        if len(cgrid)>27*density:
            cgrid = cgrid[np.linspace(0,len(cgrid)-1,27*density).astype(int)]
        if len(dgrid)>18*density:
            dgrid = dgrid[np.linspace(0,len(dgrid)-1,18*density).astype(int)]
        cheap, dear = [entry.ravel() for entry in np.meshgrid(cgrid,dgrid)]
        cheap, dear = np.r_[cheap, limits[0]], np.r_[dear, limits[1]]
    slopes1 = np.zeros_like(cheap)
    slopes2 = np.zeros_like(cheap)
    constant = np.zeros_like(cheap)
    for wk in range(first,last):
        qty, rate, reward = case.spot[fam][wk]
        ind = np.searchsorted(-rate,-premium,'left') if premium > 0 else len(qty)-1
        cross = qty[ind]
        cheap_index = np.searchsorted(qty,cheap,'right')-1
        total_index = np.searchsorted(qty,cheap+dear,'right')-1
        if len(procs)==1:
            marginal = rate[cheap_index]
            loc = cheap_index
        else:
            marginal = np.where(cheap>=cross, rate[cheap_index], np.where(cheap+dear<=cross, rate[total_index], premium))
            loc = np.where(cheap>=cross, cheap_index, np.where(cheap+dear<=cross, total_index, ind))
        slopes1 += marginal
        slopes2 += np.maximum(0., marginal-premium)
        constant += reward[loc]-qty[loc]*marginal
    result = np.unique(np.round(np.c_[slopes1,slopes2,constant],8),axis=0)
    return result


def investment(case, dates, deadline, initial=None):
    dates = sorted(set(dates))
    matrix = Matrix()
    nt = len(dates)
    np_ = len(case.proc)
    open_keys, investments, balance, caps = {}, {}, {}, {}
    start_cap = case.accounting(*initial)[2] if initial is not None else None
    configs = list(case.plants.values()) + [case.wh]
    for tid, wk in enumerate(dates):
        nxt = dates[tid+1] if tid+1<nt else case.T
        previous = dates[tid-1] if tid else -1
        for pid,spec in enumerate(configs):
            previous_open = spec.get('X0', spec.get('Y0',0))
            initval = initial[1][wk,pid] if initial is not None else previous_open
            var = matrix.var(spec['CU_usd_week']*(nxt-wk)/1000., lb=previous_open, binary=True, start=initval)
            open_keys[tid,pid] = var
            if tid:
                matrix.row([(open_keys[tid-1,pid],1),(var,-1)],0)
        terms = []
        wealth = float(np.dot(case.budget[previous+1:wk+1], case.final_value[previous+1:wk+1]))/1000.
        if tid:
            terms.append((balance[tid-1],-1.))
        money = matrix.var(start=0.)
        balance[tid] = money
        terms.append((money,1.))
        for pid,spec in enumerate(configs):
            amount = spec['CO_usd'] * case.final_value[wk] / 1000.
            terms.append((open_keys[tid,pid],amount))
            if tid:
                terms.append((open_keys[tid-1,pid],-amount))
            else:
                wealth += amount*spec.get('X0',spec.get('Y0',0))
        for proc,(pid,name,fam,spec) in enumerate(case.proc):
            option_vars = []
            caplink = []
            for eid,option in enumerate(spec['options']):
                cost = option['CA_usd'] * case.final_value[wk] / 1000.
                upkeep = option['CC_usd_week']*(case.T-wk)/1000.
                var = matrix.var(cost+upkeep, binary=True, start=int(initial is not None and initial[0][wk,proc]==eid))
                investments[tid,proc,eid] = var
                option_vars.append((var,1.))
                caplink.append((var,-option['K_lb_week']/1000.))
                terms.append((var,cost))
            matrix.row(option_vars+[(open_keys[tid,pid],-1.)],0.)
            cap = matrix.var(start=(start_cap[wk,proc]/1000) if initial is not None else 0.)
            caps[tid,proc] = cap
            if tid:
                caplink.append((caps[tid-1,proc],-1.))
            matrix.eq(caplink+[(cap,1.)])
        matrix.eq(terms,wealth)
        for pid,name in enumerate(case.names):
            matrix.row([(caps[tid,proc],case.proc[proc][3]['cCap']) for proc in case.plant_proc[pid]]+
                       [(open_keys[tid,pid],-case.plants[name]['CapMax_lb_week']/1000.)],0)
        for fam in case.families:
            curves = support(case,fam,wk,nxt)
            max_reward = sum(case.spot[fam][ww][2][-1] for ww in range(wk,nxt))/1000.
            if max_reward < .000001:
                continue
            cheapest, *dear = case.fam_proc[fam]
            init_earn = 0.
            if initial is not None and initial[1][wk,-1]:
                cheaper_cap = start_cap[wk,cheapest]*case.proc[cheapest][3]['Umax']
                higher_cap = start_cap[wk,dear[0]]*case.proc[dear[0]][3]['Umax'] if dear else 0.
                vals = (curves[:,0]*cheaper_cap+curves[:,1]*higher_cap+np.maximum(0.,curves[:,2]))/1000.
                init_earn = max(0.,min(max_reward,vals.min()))
            earn = matrix.var(-1., max_reward+1.e-7,start=init_earn)
            matrix.row([(earn,1.),(open_keys[tid,len(case.names)],-max_reward)],0.)
            for slope1,slope2,offset in curves:
                coeffs = [(earn,1.),(caps[tid,cheapest],-slope1*case.proc[cheapest][3]['Umax'])]
                if dear:
                    coeffs.append((caps[tid,dear[0]],-slope2*case.proc[dear[0]][3]['Umax']))
                matrix.row(coeffs, max(0.,offset)/1000.+1.e-8)
    if initial is not None:
        spending,cash,_,_ = case.accounting(*initial)
        for tid,wk in enumerate(dates):
            matrix.start[balance[tid]] = cash[wk]*case.final_value[wk]/1000.
    sol, _, info = matrix.solve(usable_time(deadline), start=initial is not None, gap=0.0006)
    if sol is None:
        return initial
    install, openings = case.empty()
    for (idx, pid), value in open_keys.items():
        first = dates[idx]
        last = dates[idx+1] if idx+1<len(dates) else case.T
        openings[first:last,pid] = int(sol[value] > .5)
    for (idx,proc,eid), value in investments.items():
        if sol[value] > .5:
            install[dates[idx],proc] = eid
    spending,cash,_,_ = case.accounting(install,openings)
    if cash.min() < -1.e-6:
        log('Investment proposal rejected: budget violation',cash.min())
        return initial
    log('Investment surrogate', round(-info.objective_function_value*1000,2), 'gap',round(info.mip_gap,5), 'cash',round(cash[-1],2),
        [(wk+1,case.proc[pr][1],case.proc[pr][2],case.proc[pr][3]['options'][install[wk,pr]]['id']) for wk,pr in zip(*np.where(install>=0))])
    return install, openings


class FamilyPaths:
    def __init__(self, case, search, fam, dates, pooling):
        from itertools import product

        self.case, self.search, self.fam, self.dates = case, search, fam, np.array(dates)
        self.proc = case.fam_proc[fam]
        self.plants = [case.proc[proc][0] for proc in self.proc]
        self.dates_end = np.r_[self.dates[1:],case.T]
        self.size = len(self.proc)
        peak = max(row[0][-1] for row in case.spot[fam])
        increments, cap_grid = [], []
        self.configs = [case.proc[index][3] for index in self.proc]
        for proc, cfg in zip(self.proc,self.configs):
            pid, name, _, _ = case.proc[proc]
            inc = [0.] + [option['K_lb_week'] for option in cfg['options']]
            cap_limit = case.plants[name]['CapMax_lb_week']/cfg['cCap']
            cap_limit = min(cap_limit,peak/cfg['Umax']+max(inc))
            reached, queue = {0.}, [0.]
            for a in queue:
                for z in inc[1:]:
                    end = a+z
                    if end not in reached and end<=cap_limit:
                        reached.add(end)
                        queue.append(end)
            cap_grid.append(sorted(reached))
            increments.append(inc)
        self.cap = np.array(list(product(*cap_grid)))
        index = {tuple(row):idx for idx,row in enumerate(self.cap)}
        self.act = np.array(list(product(*(range(len(inc)) for inc in increments))))
        action_cap = np.array([[increments[j][level] for j,level in enumerate(action)] for action in self.act])
        self.action_cost = np.array([sum(cfg['options'][level-1]['CA_usd'] for cfg,level in zip(self.configs,action) if level) for action in self.act])
        self.action_maint = np.array([sum(cfg['options'][level-1]['CC_usd_week'] for cfg,level in zip(self.configs,action) if level) for action in self.act])
        self.future = np.zeros((len(index),len(self.act)),dtype=np.int32)
        for idx,row in enumerate(self.cap):
            self.future[idx] = [index.get(tuple(after),-1) for after in row+action_cap]
        self.valid = self.future>=0
        self.reward = np.zeros((len(dates),len(index)))
        usage = np.array([cfg['Umax'] for cfg in self.configs])
        flow = np.array([case.plants[case.names[pid]]['UF_lb_week'] for pid in self.plants])
        effective = np.minimum(flow[None,:],self.cap*usage[None,:])
        cheap = effective[:,0]
        dear = effective[:,1] if self.size>1 else np.zeros(len(cheap))
        premium = case.premium[fam]

        def evaluate(lengths, rates, duration):
            cumul = np.r_[0.,np.cumsum(lengths)]
            benefit = np.r_[0.,np.cumsum(lengths*rates)]
            cut = cumul[np.searchsorted(-rates,-premium,'left')] if premium>0 else cumul[-1]
            main = cheap*duration
            total = np.maximum(main,np.minimum((cheap+dear)*duration,cut))
            return np.interp(total,cumul,benefit)-np.maximum(0.,total-main)*premium

        spot = case.spot[fam]
        for idx,(first,last) in enumerate(zip(self.dates,self.dates_end)):
            spot_reward = np.zeros(len(cheap))
            for qty,rate,_ in spot[first:last]:
                spot_reward += evaluate(np.diff(qty),rate[:-1],1.)
            if pooling > 0 and last>first+1:
                pooled = np.zeros(len(cheap))
                for begin in range(first,last,8):
                    end = min(begin+8,last)
                    lengths = np.concatenate([np.diff(row[0]) for row in spot[begin:end]])
                    rates = np.concatenate([row[1][:-1] for row in spot[begin:end]])
                    order = np.argsort(-rates)
                    pooled += evaluate(lengths[order],rates[order],float(end-begin))
                spot_reward = (1.-pooling)*spot_reward + pooling*pooled
            self.reward[idx] = spot_reward / 1000.
        self.base_cost = (self.action_cost[None,:]*case.final_value[self.dates,None]+
                          self.action_maint[None,:]*(case.T-self.dates[:,None]))/1000.
        self.paths = {}

    def add(self, actions):
        key = tuple(actions)
        if key in self.paths:
            return key
        case = self.case
        chosen = np.asarray(actions)
        state = 0
        states = []
        for action in chosen:
            state = self.future[state,action]
            if state<0:
                return None
            states.append(state)
        caps = self.cap[states]
        invested = self.action_cost[chosen]*case.final_value[self.dates]/1000.
        cost = self.base_cost[np.arange(len(actions)),chosen].sum()-self.reward[np.arange(len(actions)),states].sum()
        self.paths[key] = (cost,caps,np.cumsum(invested))
        return key

    def from_plan(self, initial):
        acts = initial[0][self.dates[:,None],self.proc]+1
        return self.add([int(np.nonzero(np.all(self.act==actions,axis=1))[0][0]) for actions in acts])

    def price(self, money, site, warehouse, maxcap, perturbation=None):
        case = self.case
        n = len(self.dates)
        stage = self.reward - (self.cap>0).any(axis=1)[None,:]*warehouse[:,None]
        for j,pid in enumerate(self.plants):
            stage = stage - site[:,pid,None]*(self.cap[:,j]>0)[None,:] - maxcap[:,pid,None]*(self.cap[:,j]*self.configs[j]['cCap']/1000.)[None,:]
        if perturbation is not None:
            stage = stage*perturbation
        action_cost = self.base_cost + (money*case.final_value[self.dates]/1000.)[:,None]*self.action_cost[None,:]
        continuation = np.zeros(len(self.cap))
        moves = np.empty((n,len(self.cap)),dtype=np.int8)
        for tid in range(n-1,-1,-1):
            candidate = (continuation+stage[tid])[self.future] - action_cost[tid]
            candidate[~self.valid] = -INF
            moves[tid] = candidate.argmax(axis=1)
            continuation = candidate[np.arange(len(self.cap)),moves[tid]]
        state = 0
        sequence = []
        for tid in range(n):
            action = int(moves[tid,state])
            sequence.append(action)
            state = self.future[state,action]
        return self.add(sequence)


def path_investment(case, search, dates, deadline, initial, pooling=0., diversify=False):
    dates = sorted(set(dates))
    nt = len(dates)
    np_ = len(case.names)
    config = list(case.plants.values())+[case.wh]
    graphs = [FamilyPaths(case,search,fam,dates,pooling) for fam in case.families]
    selected = [graph.from_plan(initial) for graph in graphs]
    if any(key is None for key in selected):
        return None
    rng = np.random.default_rng(8055)
    no_site = np.zeros((nt,np_))
    no_warehouse = np.zeros(nt)
    weeks = np.array(dates)
    for graph in graphs:
        graph.add([0]*nt)
        for i in range(50):
            if i<18:
                money = np.full(nt,np.geomspace(.1,70.,18)[i])
            else:
                knots = np.linspace(0,case.T,7)
                base = np.interp(weeks,knots,rng.uniform(-2.,4.,len(knots)))
                money = np.exp(base)
            graph.price(money,no_site,no_warehouse,no_site)

    def master(mip, time_budget):
        matrix = Matrix()
        open_rows = [[[] for _ in range(np_+1)] for _ in range(nt)]
        budget_rows = [[] for _ in dates]
        caps = [[[] for _ in case.names] for _ in dates]
        opens = np.zeros((nt,np_+1),dtype=int)
        levels = np.array([entry.get('X0',entry.get('Y0',0)) for entry in config])
        for t,wk in enumerate(dates):
            dur = (dates[t+1] if t+1<nt else case.T)-wk
            for pid,cfg in enumerate(config):
                ca = cfg['CO_usd']*case.final_value[wk]/1000.
                co = cfg['CU_usd_week']*dur/1000.
                col = matrix.var(co+ca,1.,levels[pid],mip,start=initial[1][wk,pid])
                opens[t,pid] = col
                if t:
                    prev = opens[t-1,pid]
                    matrix.row([(prev,1.),(col,-1.)],0.)
                    matrix.cost[prev] -= ca
                for s in range(t,nt):
                    budget_rows[s].append((col,ca))
                    if t:
                        budget_rows[s].append((prev,-ca))
                if pid!=np_:
                    caps[t][pid].append((col,-cfg['CapMax_lb_week']/1000.))
        families = []
        f_link = np.empty((len(graphs),nt,np_+1),dtype=int)
        f_link.fill(-1)
        for fam_idx,graph in enumerate(graphs):
            indicators = [[[] for _ in range(np_+1)] for _ in dates]
            keys = {}
            for key,(cost,capacity,invested) in graph.paths.items():
                idx = matrix.var(cost,1.,0.,mip,start=int(key==selected[fam_idx]))
                keys[key] = idx
                for t,paid in enumerate(invested):
                    if paid!=0:
                        budget_rows[t].append((idx,paid))
                        indicators[t][-1].append((idx,1.))
                for k,pid in enumerate(graph.plants):
                    for t,avail in enumerate(capacity[:,k]):
                        if avail>0:
                            indicators[t][pid].append((idx,1.))
                            caps[t][pid].append((idx,avail*graph.configs[k]['cCap']/1000.))
            matrix.eq([(idx,1.) for idx in keys.values()],1.)
            families.append(keys)
            for t in range(nt):
                for pid in graph.plants+[np_]:
                    f_link[fam_idx,t,pid] = matrix.row(indicators[t][pid]+[(opens[t,pid],-1.)],0.)
        if mip and diversify:
            same_final_mix = []
            for graph, keys, initial_key in zip(graphs,families,selected):
                initial_cap = graph.paths[initial_key][1][-1]
                same_final_mix.extend((column,1.) for key,column in keys.items()
                                      if np.array_equal(graph.paths[key][1][-1], initial_cap))
            matrix.row(same_final_mix,len(graphs)-1.)
        cap_ids = np.empty((nt,np_),dtype=int)
        bud_ids = []
        starting_value = sum(cfg['CO_usd']*initial_value*case.final_value[dates[0]] for cfg,initial_value in zip(config,levels))/1000.
        for t,wk in enumerate(dates):
            bud_ids.append(matrix.row(budget_rows[t], search.available[wk]/1000.+starting_value))
            for pid in range(np_):
                cap_ids[t,pid] = matrix.row(caps[t][pid],0.)
        sol, dual, info = matrix.solve(time_budget, start=mip and not diversify, gap=.00010)
        return sol,dual,info,np.array(bud_ids),cap_ids,f_link,families

    rounds = 0
    while usable_time(deadline)>31. and rounds<24:
        rounds += 1
        _, dual, _, b_id, c_id, l_id, _ = master(False,min(4.,usable_time(deadline)-25.))
        if dual is None:
            break
        money = np.cumsum(np.maximum(0.,-dual[b_id])[::-1])[::-1]
        maxcap = np.maximum(0.,-dual[c_id])
        old_count = sum(len(graph.paths) for graph in graphs)
        for f_idx,graph in enumerate(graphs):
            link = np.maximum(0.,-dual[l_id[f_idx]])
            link[l_id[f_idx]<0] = 0.
            for scale in [1.,.70,1.45,.45,2.2]:
                graph.price(money*scale,link[:,:-1],link[:,-1],maxcap)
            for _ in range(4):
                graph.price(money*np.exp(rng.normal(0.,.35)),link[:,:-1]*.65,link[:,-1]*.65,maxcap,
                            np.exp(rng.normal(0.,.11,(nt,1))))
        if sum(len(graph.paths) for graph in graphs)==old_count:
            break
    sol, _, info, _, _, _, families = master(True,usable_time(deadline))
    if sol is None:
        return initial
    installs = case.empty()[0]
    for graph, keys in zip(graphs,families):
        chosen = max(keys,key=lambda key:sol[keys[key]])
        installs[graph.dates[:,None],graph.proc] = graph.act[np.asarray(chosen)]-1
    ans = search.encode(installs)
    mincash = case.accounting(*ans)[1].min()
    if mincash < -1.e-6:
        return initial
    log('Family paths', sum(len(graph.paths) for graph in graphs), 'rounds',rounds,'pooling',pooling,
        'surrogate',round(search.evaluate(installs)[0]-case.offset,2),'gap',round(info.mip_gap,5))
    return ans


class Plan:
    def __init__(self, case):
        self.input = np.zeros((case.T, len(case.proc), case.M))
        self.inventory = np.zeros((case.T, case.M))
        self.sold = np.zeros((case.T, case.M))
        self.choice = np.full((case.T, case.M), -1, dtype=np.int32)
        for wk, active in enumerate(case.dem):
            for m, demand in active.items():
                self.choice[wk,m] = demand.baseline
        self.dual = np.zeros((case.T,case.M))
        self.store_sold = [{} for _ in range(case.T)]

    def copy(self):
        result = Plan.__new__(Plan)
        for key,value in vars(self).items():
            setattr(result,key,value.copy())
        return result


def revenue(case, plan, first=0, last=None):
    if last is None:
        last = case.T
    value = 0.
    for wk in range(first,last):
        for m,demand in case.dem[wk].items():
            option = plan.choice[wk,m]
            value += demand.slope[option]*plan.sold[wk,m]-demand.loss[option]-demand.constant
    for proc, (pid, _, _, _) in enumerate(case.proc):
        value -= (plan.input[first:last,proc,:].sum(axis=0)*case.in_cost[pid]).sum()
    value -= plan.inventory[first:last].sum(axis=0) @ (case.hold/case.weight)
    return float(value)


def objective(case, invest, plan):
    spending, cash, capacity, upkeep = case.accounting(*invest)
    return float(revenue(case,plan)-upkeep+cash[-1]*case.interest[-1])


def assert_plan(case, invest, plan):
    install, opened = invest
    spending, cash, cap, _ = case.accounting(*invest)
    tol = 2.e-6
    assert cash.min() >= -tol
    assert spending.min() >= -tol
    assert np.min(np.diff(opened,axis=0)) >= 0
    assert np.min(plan.input) >= -tol and np.min(plan.inventory) >= -tol and np.min(plan.sold) >= -tol
    if (np.max(np.abs(np.vstack([case.init_stock,plan.inventory[:-1]]) + plan.input.sum(axis=1)-plan.inventory-plan.sold)) > tol):
        raise ValueError('Warehouse inventory does not balance')
    for wk, special in enumerate(case.store_dem):
        store_totals = {}
        for m,group in special.items():
            option = plan.choice[wk,m]
            shipped = plan.store_sold[wk].get(m,{})
            pool = plan.sold[wk,m]-sum(shipped.values())
            assert -tol <= pool <= group[-1][option]+tol
            for store,mass in shipped.items():
                assert -tol <= mass <= group[store][option]+tol
                store_totals[store] = store_totals.get(store,0.)+mass
        assert max(store_totals.values(),default=0.) <= case.wh['UF_lb_week']+tol
    row_warehouse = opened[:,-1]
    space = plan.inventory.sum(axis=1)
    outbound = plan.sold.sum(axis=1)
    assert np.max(outbound-row_warehouse*case.wh['OW_lb_week']) <= tol
    for pid, (name,spec) in enumerate(case.plants.items()):
        processes = case.plant_proc[pid]
        weight_used = plan.input[:,processes,:].sum(axis=(1,2))
        space += weight_used/case.freq[pid]
        assert np.max(weight_used-row_warehouse*spec['UF_lb_week']) <= tol
        total_cap = np.zeros(case.T)
        for proc in processes:
            _, _, fam, cfg = case.proc[proc]
            assert np.max((install[:,proc]>=0)-opened[:,pid]) <= 0
            total_cap += cap[:,proc]*cfg['cCap']
            assert np.max(plan.input[:,proc,:].sum(axis=1)-cap[:,proc]*cfg['Umax']) <= tol
            other = [m for m in range(case.M) if case.family[m]!=fam]
            assert np.max(np.abs(plan.input[:,proc,other])) <= tol
        assert np.max(total_cap-opened[:,pid]*spec['CapMax_lb_week']) <= tol
    assert np.max(space-row_warehouse*case.wh['SW_lb']) <= tol
    for wk, active in enumerate(case.dem):
        for m in range(case.M):
            if m in active:
                option = plan.choice[wk,m]
                assert 0 <= option < len(active[m].cap)
                assert plan.sold[wk,m] <= active[m].cap[option]+tol
            else:
                assert plan.sold[wk,m] <= tol


def dispatch(case, invest, first, last, plan, mode, deadline, filter_gap=INF):
    _, openings = invest
    capacities = case.accounting(*invest)[2]
    start_stock = case.init_stock if first == 0 else plan.inventory[first-1]
    end_stock = np.zeros(case.M) if last == case.T else plan.inventory[last-1]
    able = np.zeros(case.M, dtype=bool)
    for m, processes in enumerate(case.prod_proc):
        able[m] = any(np.any(capacities[first:last,pr] > 0) for pr in processes) or start_stock[m]>1.e-12 or end_stock[m]>1.e-12
    if not np.any(able):
        return plan.copy(), 0.
    matrix = Matrix()
    incol, stockcol, salevars, pricevars, balance_rows, store_vars = {}, {}, {}, {}, {}, {}
    prior_stock = {}
    for wk in range(first,last):
        start_y = openings[wk,-1]
        if not start_y and not np.any(start_stock) and not np.any(end_stock):
            continue
        space = []
        handling = []
        outgoing = {}
        source_flow = [[] for name in case.names]
        process_usage = [[] for proc in case.proc]
        now_stock = {}
        for m in np.flatnonzero(able):
            demand = case.dem[wk].get(m)
            inbound = []
            for proc in case.prod_proc[m]:
                pid, name, fam, spec = case.proc[proc]
                cap = capacities[wk,proc]*spec['Umax']
                cap = min(cap,case.plants[name]['UF_lb_week']*start_y)
                if cap < 1.e-9:
                    continue
                idx = matrix.var(case.in_cost[pid,m], cap, start=plan.input[wk,proc,m])
                incol[wk,proc,m] = idx
                inbound.append((idx,1.))
                source_flow[pid].append((idx,1.))
                process_usage[proc].append((idx,1.))
                space.append((idx,1./case.freq[pid]))
            if wk==last-1:
                stock_lo = stock_hi = end_stock[m]
            else:
                stock_lo = 0.
                stock_hi = case.wh['SW_lb']*start_y
            terms = inbound
            ih = matrix.var(case.hold[m]/case.weight[m], stock_hi, stock_lo, start=plan.inventory[wk,m])
            stockcol[wk,m] = ih
            now_stock[m] = ih
            space.append((ih,1.))
            terms.append((ih,-1.))
            if m in prior_stock:
                terms.append((prior_stock[m],1.))
            rhs = -start_stock[m] if wk==first else 0.
            if demand is not None and start_y:
                prior_opt = plan.choice[wk,m]
                sv = []
                store_dem = case.store_dem[wk].get(m)
                def add_sales(pick, zcol=None):
                    groups = [(-1,demand.cap[pick])] if store_dem is None else [(store,caps[pick]) for store,caps in store_dem.items()]
                    exact = plan.store_sold[wk].get(m,{})
                    for store,bound in groups:
                        if bound<1.e-10:
                            continue
                        warm_qty = exact.get(store,0.) if store!=-1 else plan.sold[wk,m]-sum(exact.values())
                        sale = matrix.var(-demand.slope[pick],bound,start=max(0.,warm_qty) if pick==prior_opt else 0.)
                        sv.append(sale)
                        if zcol is not None:
                            matrix.row([(sale,1.),(zcol,-bound)],0.)
                        if store!=-1:
                            outgoing.setdefault(store,[]).append((sale,1.))
                            store_vars.setdefault((wk,m,store),[]).append(sale)
                if mode=='hull':
                    for dq, slope in zip(demand.length,demand.rate):
                        sv.append(matrix.var(-slope,dq))
                elif mode=='fixed':
                    add_sales(prior_opt)
                else:
                    picks = demand.options if store_dem is None else np.arange(len(demand.cap),dtype=np.int32)
                    if np.isfinite(filter_gap) and len(picks)>1:
                        dual = plan.dual[wk,m]
                        if dual > 0.:
                            value = demand.cap[picks]*np.maximum(0.,demand.slope[picks]-dual)-demand.loss[picks]
                            picks = picks[(value >= value.max()-filter_gap) | (picks==prior_opt)]
                    if prior_opt not in picks:
                        picks = np.r_[picks,prior_opt]
                    if len(picks)==1:
                        add_sales(picks[0])
                    else:
                        zcols = []
                        for pick in picks:
                            selected = int(pick == prior_opt)
                            idx = matrix.var(demand.loss[pick], binary=True, start=selected)
                            add_sales(pick,idx)
                            zcols.append(idx)
                        pricevars[wk,m] = picks, zcols
                        matrix.eq([(c,1.) for c in zcols],1.)
                handling.extend((s,1.) for s in sv)
                terms.extend((s,-1.) for s in sv)
                salevars[wk,m] = sv
            balance_rows[wk,m] = matrix.eq(terms,rhs)
        matrix.row(space,case.wh['SW_lb']*start_y)
        matrix.row(handling,case.wh['OW_lb_week']*start_y)
        for shipments in outgoing.values():
            matrix.row(shipments,case.wh['UF_lb_week'])
        for pid, name in enumerate(case.names):
            if source_flow[pid]:
                matrix.row(source_flow[pid],case.plants[name]['UF_lb_week']*start_y)
        for proc,values in enumerate(process_usage):
            if values:
                matrix.row(values,capacities[wk,proc]*case.proc[proc][3]['Umax'])
        prior_stock = now_stock
    warm = mode == 'mip' and len(matrix.integer) > 0
    solution, dual, info = matrix.solve(usable_time(deadline), start=warm, ipm=last-first>80, gap=.00025)
    if solution is None:
        return None, None
    result = plan.copy()
    result.input[first:last] = 0.
    result.inventory[first:last] = 0.
    result.sold[first:last] = 0.
    result.store_sold[first:last] = [{} for _ in range(first,last)]
    for index,col in incol.items():
        result.input[index] = max(0.,solution[col])
    for index,col in stockcol.items():
        result.inventory[index] = max(0.,solution[col])
    for index,sales in salevars.items():
        result.sold[index] = max(0.,sum(solution[sales]))
    for (wk,m,store),cols in store_vars.items():
        result.store_sold[wk].setdefault(m,{})[store] = max(0.,sum(solution[cols]))
    for index,(options,zcols) in pricevars.items():
        result.choice[index] = options[np.argmax(solution[zcols])]
    if dual is not None and mode=='hull':
        for index,row in balance_rows.items():
            result.dual[index] = dual[row]
    return result, -info.objective_function_value


def reprice(case, hull, style):
    result = hull.copy()
    for wk, data in enumerate(case.dem):
        for m,demand in data.items():
            qty = hull.sold[wk,m]
            if qty < 1.e-10:
                result.choice[wk,m] = demand.baseline
                continue
            if style == 1:
                dual = hull.dual[wk,m]
                attainable = np.minimum(qty,demand.cap)
                result.choice[wk,m] = np.argmax((demand.slope-dual)*attainable-demand.loss-0.02*np.abs(demand.cap-qty))
            elif style == 2:
                dual = hull.dual[wk,m]
                result.choice[wk,m] = np.argmax(np.maximum(0.,demand.slope-dual)*demand.cap-demand.loss)
            else:
                value = demand.slope*np.minimum(qty,demand.cap)-demand.loss
                result.choice[wk,m] = np.argmax(value)
    return result


def initial_operations(case, invest, deadline, alternatives=False):
    seed = Plan(case)
    if not np.any(invest[0]>=0):
        return seed, objective(case,invest,seed)
    left = usable_time(deadline)
    hull, bound = (dispatch(case,invest,0,case.T,seed,'hull',min(deadline,time.monotonic()+max(22.,left*.65)))
                   if left>37. else (None,None))
    if hull is None:
        log('Horizon relaxation unavailable; dispatching shorter windows')
        for first in range(0,case.T,13):
            if usable_time(deadline)<.2:
                break
            last = min(case.T,first+13)
            loc, _ = dispatch(case,invest,first,last,seed,'hull',min(deadline,time.monotonic()+3.))
            if loc is None:
                continue
            rseed = reprice(case,loc,0)
            loc, _ = dispatch(case,invest,first,last,rseed,'fixed',min(deadline,time.monotonic()+3.))
            if loc is not None:
                seed = loc
        return seed, objective(case,invest,seed)
    best = seed
    best_obj = objective(case,invest,best)
    _, cash, _, upkeep = case.accounting(*invest)
    upper_bound = bound-case.offset-upkeep+cash[-1]*case.interest[-1]
    for style in range(3 if alternatives else 1):
        if usable_time(deadline)<.3:
            break
        repriced = reprice(case,hull,style)
        solution, _ = dispatch(case,invest,0,case.T,repriced,'fixed',deadline)
        if solution is not None:
            value = objective(case,invest,solution)
            if value>best_obj:
                assert_plan(case,invest,solution)
                best,best_obj = solution,value
    log('Dispatch', round(best_obj,4), 'fixed-investment relaxation', round(upper_bound,4))
    return best,best_obj


def price_potential(case, plan):
    potential = np.zeros(case.T)
    for wk,data in enumerate(case.dem):
        for m,demand in data.items():
            dual = plan.dual[wk,m]
            if dual <= 0.:
                continue
            choice = plan.choice[wk,m]
            adjusted = demand.slope-dual
            ideal = np.max(np.maximum(0.,adjusted)*demand.cap-demand.loss)
            current = adjusted[choice]*plan.sold[wk,m]-demand.loss[choice]
            potential[wk] += max(0.,ideal-current)
    return potential


def local_operations(case, invest, plan, deadline, width, offset, maxsec, filter_gap):
    starts = list(range(offset,case.T,width))
    if not starts or starts[0] != 0:
        starts.insert(0,0)
    windows = list(zip(starts,starts[1:]+[case.T]))
    if np.any(plan.dual):
        potential = price_potential(case,plan)
        windows.sort(key=lambda win: -potential[slice(*win)].sum())
    for ix,(first,last) in enumerate(windows):
        seconds = usable_time(deadline)
        if seconds < .3:
            break
        allowance = min(seconds,maxsec, max(.35,seconds/(len(windows)-ix)))
        result, _ = dispatch(case,invest,first,last,plan,'mip',min(deadline,time.monotonic()+allowance),filter_gap)
        if result is not None and revenue(case,result,first,last) > revenue(case,plan,first,last)+1.e-5:
            plan = result
    assert_plan(case,invest,plan)
    return plan,objective(case,invest,plan)


def number(value):
    if -5.e-11<value<5.e-11:
        return '0'
    return format(float(value),'.14g')


def label(key):
    key = int(key)
    return f'{key>>32}/{key&0xffffffff}'


def export(case, invest, plan, path):
    assert_plan(case,invest,plan)
    obj = objective(case,invest,plan)
    spending, cash, cap, _ = case.accounting(*invest)
    installs, openings = invest
    total_entries = 0
    file_path = Path(path)
    tmp = file_path.with_name(file_path.name+'.partial')
    header = {
        'problem_id': case.instance['problem_id'],
        'schema_version': 'benchmark.template.v1',
        'instance_sha256': hashlib.sha256(case.raw).hexdigest(),
        'objective': obj,
    }
    weight = case.weight
    proc_specs = case.proc
    whname = case.whname
    with tmp.open('w', buffering=1024*1024, encoding='ascii') as stream:
        stream.write(json.dumps(header,separators=(',',':'))[:-1] + ',"decisions":{')
        n_written = 0
        def write(items):
            nonlocal n_written
            if items:
                if n_written:
                    stream.write(',\n')
                stream.write(','.join(items))
                n_written += len(items)
        write([f'"w[{wk}]":{number(v)}' for wk,v in enumerate(cash)])
        write([f'"Nc[{wk}]":{number(v)}' for wk,v in enumerate(spending)])
        for wk, records in case.read_menu():
            tw = wk+1
            sub = f'{tw},1]'
            base = [f'"X[{name},{tw}]":{openings[wk,pid]}' for pid,name in enumerate(case.names)]
            base.append(f'"Y[{whname},{tw}]":{openings[wk,-1]}')
            for proc, (_, name, fam, spec) in enumerate(proc_specs):
                base.append(f'"G[{name},{fam},{tw}]":{number(cap[wk,proc])}')
                for eid, option in enumerate(spec['options']):
                    base.append(f'"Z[{name},{option["id"]},{fam},{tw}]":{int(installs[wk,proc]==eid)}')
                for m in case.fam_prod[fam]:
                    qty = number(plan.input[wk,proc,m]/weight[m])
                    upc = case.scope[m]
                    base.append(f'"Q[{name},{upc},{sub}":{qty}')
                    base.append(f'"S_pw[{name},{whname},{upc},{sub}":{qty}')
            for m,upc in enumerate(case.scope):
                base.append(f'"H[{whname},{upc},{sub}":{number(plan.inventory[wk,m]/weight[m])}')
            write(base)
            if not len(records):
                continue
            cuts = np.r_[0,np.flatnonzero(records['upc'][1:]!=records['upc'][:-1])+1,len(records)]
            indexes = np.searchsorted(case.scope,records['upc'][cuts[:-1]])
            weekout = []
            for m,lo,hi in zip(indexes.tolist(),cuts[:-1],cuts[1:]):
                rows = records[lo:hi]
                upc = case.scope[m]
                capkey, inverse = case.option_keys(rows)
                tags = [label(v) for v in capkey]
                selected = int(plan.choice[wk,m])
                demand = case.dem[wk][m]
                weekout.extend(f'"D[{tag},{upc},{sub}":{int(k==selected)}' for k,tag in enumerate(tags))
                stores, storeids = np.unique(rows['store'],return_inverse=True)
                store_qty = np.zeros(len(stores))
                mask = np.flatnonzero(inverse==selected)
                true_qty = rows['qty'][mask].astype(float)/1000.
                exact = plan.store_sold[wk].get(m,{})
                special = case.store_dem[wk].get(m,{})
                served = np.zeros(len(mask))
                pool = np.ones(len(mask),dtype=bool)
                for idx,store in enumerate(rows['store'][mask].tolist()):
                    if store in special:
                        pool[idx] = False
                        served[idx] = min(true_qty[idx],exact.get(store,0.)/weight[m])
                quota = true_qty[pool].sum()
                fraction = np.clip((plan.sold[wk,m]/weight[m]-served.sum())/quota,0.,1.) if quota>0. else 0.
                served[pool] = true_qty[pool]*fraction
                store_qty[storeids[mask]] = served
                weekout.extend(f'"S_wc[{whname},{store},{upc},{sub}":{number(value)}' for store,value in zip(stores,store_qty))
                uvalues = ['0']*len(rows)
                values = [number(v) for v in np.maximum(0.,true_qty-served)]
                for at,val in zip(mask.tolist(),values):
                    uvalues[at] = val
                suffix = [f',{tag},{sub}":' for tag in tags]
                prefix = [f'"U[{store},{upc}' for store in stores]
                weekout.extend(prefix[sid]+suffix[k]+value for sid,k,value in zip(storeids.tolist(),inverse.tolist(),uvalues))
            write(weekout)
        stream.write('}}\n')
        total_entries = n_written
    expected = case.instance.get('native_variables', total_entries)
    if expected != total_entries:
        raise ValueError(f'Export wrote {total_entries} variables, expected {expected}')
    os.replace(tmp,file_path)
    log('Exported', total_entries, 'decisions; objective', format(obj,'.10f'))


def main():
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    if len(sys.argv)!=3:
        raise SystemExit('usage: python -IB solver.py INSTANCE_PATH OUTPUT_PATH')
    path, out = sys.argv[1:]
    deadline = START+seconds
    reserve = 28. if seconds>=80 else min(28.,max(18.,.45*seconds))
    optimize_until = deadline-reserve
    case = Case(path)
    log('Loaded', case.T, 'weeks;', len(case.proc), 'plant-process pairs')
    best_invest = case.empty()
    best_plan = Plan(case)
    best_val = objective(case,best_invest,best_plan)
    first_demand = next((wk for wk,a in enumerate(case.dem) if a),0)
    releases = sorted(set([first_demand]+[wk for wk in np.flatnonzero(case.budget) if wk>=first_demand]))
    dates = sorted(set([wk+d for wk in releases for d in range(2) if wk+d<case.T]))
    try:
        search = CapitalSearch(case)
        left = usable_time(optimize_until)
        seed = search.search(time.monotonic()+min(13.,max(.15,left*.08))) if left>2. else None
        if seed is not None:
            left = usable_time(optimize_until)
            if left>1.:
                ops, value = initial_operations(case,seed,min(optimize_until,time.monotonic()+min(56.,max(3.,left*.66))))
                if value>best_val:
                    best_invest,best_plan,best_val = seed,ops,value
            left = usable_time(optimize_until)
            if left>85.:
                seeded_dates = np.flatnonzero((seed[0]>=0).any(axis=1)).tolist()
                policy_dates = sorted(set(dates+seeded_dates+[first_demand+2]+list(range(12,min(53,case.T),5))))
                candidate = path_investment(case,search,policy_dates,time.monotonic()+min(80.,max(36.,left*.20)),seed,pooling=.89)
                if candidate is not None and not np.array_equal(candidate[0],seed[0]):
                    left = usable_time(optimize_until)
                    if left>55.:
                        ops, value = initial_operations(case,candidate,min(optimize_until,time.monotonic()+min(74.,max(10.,left*.49))),left>295.)
                        if value>best_val:
                            best_invest,best_plan,best_val = candidate,ops,value
            left = usable_time(optimize_until)
            if left>205. and np.any(best_invest[0]>=0):
                seeded_dates = np.flatnonzero((best_invest[0]>=0).any(axis=1)).tolist()
                policy_dates = sorted(set(dates+seeded_dates+[first_demand+2]+list(range(12,min(53,case.T),5))))
                candidate = path_investment(case,search,policy_dates,time.monotonic()+min(52.,left*.16),best_invest,pooling=.89,diversify=True)
                if candidate is not None and not any(np.array_equal(candidate[0],inv[0]) for inv in [seed,best_invest]):
                    left = usable_time(optimize_until)
                    ops, value = initial_operations(case,candidate,min(optimize_until,time.monotonic()+min(58.,left*.30)))
                    if value>best_val-42000. and usable_time(optimize_until)>85.:
                        compare_until = min(optimize_until,time.monotonic()+22.)
                        ops,value = local_operations(case,candidate,ops,compare_until,7,0,1.2,6.)
                        if value>best_val:
                            compare_until = min(optimize_until,time.monotonic()+22.)
                            best_plan,best_val = local_operations(case,best_invest,best_plan,compare_until,7,0,1.2,6.)
                    if value>best_val:
                        best_invest,best_plan,best_val = candidate,ops,value
        for iteration,(width,offset,maximum,tolerance) in enumerate([(6,0,2.2,5.),(10,5,4.,15.),(16,8,8.,28.),(22,11,13.,INF),(14,3,14.,INF)]):
            left = usable_time(optimize_until)
            if left < (3. if iteration==0 else 16.) or not np.any(best_invest[0]>=0):
                break
            pass_deadline = min(optimize_until,time.monotonic()+min(left, maximum*(case.T//width+1)+12.))
            best_plan,best_val = local_operations(case,best_invest,best_plan,pass_deadline,width,offset,maximum,tolerance)
            log('Pricing pass', iteration+1, 'objective',round(best_val,5))
            if iteration in (0,2) and usable_time(optimize_until)>42.:
                flowing, _ = dispatch(case,best_invest,0,case.T,best_plan,'fixed',min(optimize_until,time.monotonic()+26.))
                if flowing is not None:
                    full_value = objective(case,best_invest,flowing)
                    if full_value>best_val+1.e-4:
                        assert_plan(case,best_invest,flowing)
                        best_plan,best_val = flowing,full_value
                        log('Inventory rebalanced',round(best_val,5))
    except Exception:
        traceback.print_exc()
        log('Exporting last validated incumbent')
    export(case,best_invest,best_plan,out)


if __name__ == '__main__':
    main()

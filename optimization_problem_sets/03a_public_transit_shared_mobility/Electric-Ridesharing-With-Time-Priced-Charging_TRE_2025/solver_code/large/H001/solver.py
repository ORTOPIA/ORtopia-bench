import os
import sys
import time

for _key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_key] = '1'

import base64
import io
import itertools
import json
import math
import warnings
from pathlib import Path
from typing import NamedTuple

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, OptimizeWarning, linprog, milp
from scipy.sparse import csc_matrix
from scipy.spatial.distance import cdist


class Block(NamedTuple):
    nodes: tuple
    members: tuple
    mask: int
    length: float
    span: float
    start_lo: float
    start_hi: float
    excess: float


class Route(NamedTuple):
    order: tuple
    mask: int
    cost: float
    distance: float
    topology: tuple
    starts: tuple
    amounts: tuple


def log(*args):
    print(*args, flush=True)


def words(masks):
    return np.array([(mask & ((1 << 64) - 1), mask >> 64) for mask in masks], dtype=np.uint64)


def trip_patterns(size):
    def search(path, picked, aboard):
        if path and not aboard:
            if picked == size:
                yield tuple(path)
            return
        if picked < size and len(aboard) < 4:
            yield from search(path + [picked], picked+1, aboard + [picked])
        for passenger in aboard:
            if path[-1] != passenger:
                yield from search(path + [passenger+size], picked, [other for other in aboard if other != passenger])
    return list(search([], 0, []))


class Solver:
    def __init__(self, filename, output, deadline):
        self.conf = json.loads(Path(filename).read_text())
        with np.load(Path(filename).parent / self.conf['data_file'], allow_pickle=False) as data:
            for name in data.files:
                setattr(self, name, data[name])
        self.n = self.conf['requests']
        self.k = self.conf['vehicles']
        self.end = len(self.coords)-1
        self.cbase = 2*self.n+1
        self.copies = np.arange(self.cbase, self.end)
        self.stations = self.copies[np.unique(self.site, return_index=True)[1]]
        self.copy_lists = {int(node): tuple(int(value) for value in self.copies[self.site == self.site[node-self.cbase]]) for node in self.stations}
        self.station_count = len(self.stations)
        self.initial = self.conf['initial']
        self.reserve = self.conf['reserve']
        self.cap = self.conf['battery']
        self.charge = self.conf['charge_rate']
        self.dc = self.conf['km_cost']
        self.rc = self.conf['excess_cost']
        self.energy = self.conf['kwh_per_km']
        self.speed = self.conf['time_per_km']
        self.dist = cdist(self.coords, self.coords)
        self.dtime = self.dist*self.speed
        self.direct = self.dtime[np.arange(1, self.n+1), np.arange(self.n+1, 2*self.n+1)]
        self.prefix_bill = np.r_[0., np.cumsum(np.diff(self.knots)*self.rates)]
        self.proxy = self.dc + .40*self.energy/self.charge
        self.min_station = self.dist[:, self.stations].min(axis=1)
        self.begin_station = self.dist[0,self.stations] * self.energy <= self.initial + 1e-9
        self.inbound = self.dist[0,self.stations[self.begin_station],None] + self.dist[self.stations[self.begin_station],:]
        self.start_dist = np.min(self.inbound, axis=0)
        self.start_dist = np.minimum(self.start_dist, np.where(self.dist[0]*self.energy <= self.initial, self.dist[0], np.inf))
        self.finish_dist = self.dist[:,self.end]
        self.blocks = []
        self.routes = {}
        self.route_cache = {}
        self.charge_cache = {}
        self.best = None
        self.best_value = np.inf
        self.output = Path(output)
        self.deadline = deadline
        self.random = np.random.default_rng(197599)
        self.allmask = (1 << self.n)-1
        self.pax = np.arange(1, self.n+1)
        self.model_env = None

    def left(self):
        return self.deadline - time.monotonic()

    def bill(self, times):
        return np.interp(times, self.knots, self.prefix_bill)

    def make_blocks(self, max_size):
        n = self.n
        pax = self.pax.astype(np.int16)
        matrix = self.dist
        pick, drop = np.ix_(pax, pax), np.ix_(pax+n, pax+n)
        same = (self.coords[pax,0] < self.coords[0,0])
        same = same[:,None] == same[None,:]
        prox = np.where(same, (matrix[pick]+matrix[drop])*.61, matrix[np.ix_(pax+n,pax)] + 2.5)
        np.fill_diagonal(prox, 1e3)
        ranked = np.argsort(prox, axis=1)+1
        selections = {}
        dual = None
        for size in range(2, max_size+1):
            if self.left() < (14 if size <= 3 else 65):
                break
            time_begin = time.monotonic()
            if size == 2:
                seeds = np.array(list(itertools.product(pax, repeat=2)), dtype=np.int16)
                seeds = seeds[seeds[:,0]!=seeds[:,1]]
            else:
                count = {3: 42, 4: 22, 5: 13}.get(size, 9)
                pool = ranked[:,:count].astype(np.int16)
                raw = np.repeat(pax[:,None], count, axis=1)
                seeds = np.stack([raw,pool],axis=-1).reshape(-1,2)
                for position in range(2,size):
                    cand = pool[seeds[:,-1]-1,:max(8,count-(position-2)*4)]
                    okay = (cand[:,:,None] != seeds[:,None,:]).all(axis=2)
                    if position >= 3:
                        chain = prox[seeds[:,-1,None]-1,cand-1]
                        okay &= chain <= 17.5
                    row, col = np.nonzero(okay)
                    seeds = np.column_stack((seeds[row],cand[row,col]))
            patterns = trip_patterns(size)
            local_nodes = []
            local_pick = []
            local_vals = []
            for start in range(0,len(seeds),55000):
                if size >= 4 and self.left() <= 55:
                    break
                seed = seeds[start:start+55000]
                combined = np.hstack((seed, seed+n))
                weights = self.load[seed]
                if dual is not None:
                    upper = dual[seed-1].sum(axis=1) + {3: 44, 4: 45, 5: 37}.get(size,30)
                else:
                    upper = np.full(len(seed),320.)
                for pattern in patterns:
                    aboard = np.zeros(size, dtype=int)
                    masks = []
                    for value in pattern:
                        aboard[value%size] = 1 if value < size else 0
                        if value < size:
                            masks.append(aboard.copy())
                    okay = np.ones(len(seed),dtype=bool)
                    for indicator in masks:
                        indices = np.flatnonzero(indicator)
                        if len(indices) > self.conf['capacity']//2:
                            okay &= weights[:,indices].sum(axis=1) <= self.conf['capacity']
                    ids = np.flatnonzero(okay)
                    if not len(ids):
                        continue
                    nodes = combined[ids][:,pattern]
                    leg = matrix[nodes[:,:-1],nodes[:,1:]]
                    length = leg.sum(axis=1)
                    okay = (length+self.min_station[nodes[:,0]]+self.min_station[nodes[:,-1]])*self.energy <= self.cap+1e-8
                    okay &= length*self.proxy < upper[ids]
                    if not okay.any():
                        continue
                    ids = ids[okay]
                    nodes, leg, length = nodes[okay], leg[okay], length[okay]
                    durations = self.service[nodes]
                    offset = np.column_stack((np.zeros(len(ids)), (leg*self.speed+durations[:,:-1]).cumsum(axis=1)))
                    ppos = [pattern.index(i) for i in range(size)]
                    dpos = [pattern.index(i+size) for i in range(size)]
                    ride = offset[:,dpos]-offset[:,ppos]-durations[:,ppos]
                    excess = np.maximum(ride-self.direct[seed[ids]-1],0.).sum(axis=1)
                    cost = self.proxy*length+self.rc*excess
                    okay = (ride+durations[:,dpos] <= self.rho[seed[ids]-1]+1e-8).all(axis=1)
                    okay &= (cost <= upper[ids])
                    if not okay.any():
                        continue
                    local_pick.append(np.sort(seed[ids[okay]],axis=1))
                    local_nodes.append(nodes[okay])
                    local_vals.append(np.column_stack((length[okay], offset[okay,-1]+durations[okay,-1],
                        (self.lo[nodes[okay]]-offset[okay]).max(axis=1), (self.hi[nodes[okay]]-offset[okay]).min(axis=1), excess[okay],cost[okay])))
            if not local_nodes:
                continue
            candidates = np.concatenate(local_nodes)
            member_rows = np.concatenate(local_pick)
            vals = np.concatenate(local_vals)
            code = member_rows.astype(np.int64) @ (np.int64(n+1)**np.arange(size))
            ranked_rows = np.lexsort((vals[:,-1],code))
            max_variant = {2: 2, 3: 5, 4: 6, 5: 5}.get(size,4)
            prev, best, found, distinct = -1, 0., 0, set()
            for index in ranked_rows:
                key = code[index]
                if key != prev:
                    prev, best, found, distinct = key, vals[index,-1], 0, set()
                if found >= max_variant or vals[index,-1] > best + (16 if size<=3 else 12):
                    continue
                seq = candidates[index]
                endpoint = (int(seq[0]),int(seq[-1]))
                if endpoint in distinct:
                    continue
                values = vals[index]
                if values[2]>values[3]:
                    continue
                distinct.add(endpoint)
                found += 1
                members = tuple(int(x)-1 for x in member_rows[index])
                mask = sum(1<<val for val in members)
                block = Block(tuple(map(int,seq)),members,mask,*map(float,values[:5]))
                selections.setdefault(mask,[]).append(len(self.blocks))
                self.blocks.append(block)
            self.group_blocks = selections
            self.refresh_blocks()
            if size == 2 or size == 3:
                dual = self.block_duals()
            log('blocks', size,len(self.blocks),'seconds',round(time.monotonic()-time_begin,2))
        if not self.blocks:
            raise RuntimeError('No feasible passenger blocks')

    def refresh_blocks(self):
        self.first = np.array([block.nodes[0] for block in self.blocks])
        self.last = np.array([block.nodes[-1] for block in self.blocks])
        self.length = np.array([block.length for block in self.blocks])
        self.span = np.array([block.span for block in self.blocks])
        self.excess = np.array([block.excess for block in self.blocks])
        self.bcost = self.proxy*self.length+self.rc*self.excess
        self.bm = words([block.mask for block in self.blocks])
        self.bmembers = np.full((len(self.blocks),max(len(block.members) for block in self.blocks)),self.n,dtype=np.int16)
        for idx, block in enumerate(self.blocks):
            self.bmembers[idx,:len(block.members)] = block.members
        self.block_lp_indices = np.array([values[0] for values in self.group_blocks.values()], dtype=int)

    def matrix(self, lists, total_rows=None):
        cols = len(lists)
        sizes = np.array([len(row) for row in lists], dtype=np.int32)
        pointer = np.r_[0, np.cumsum(sizes,dtype=np.int32)]
        row = np.fromiter(itertools.chain.from_iterable(lists), dtype=np.int32, count=int(pointer[-1]))
        return csc_matrix((np.ones(len(row)),row,pointer),shape=(total_rows or self.n,cols))

    def block_duals(self):
        indices = self.block_lp_indices
        mat = self.matrix([self.blocks[idx].members for idx in indices])
        obj = self.bcost[indices] + 6 + .2*(self.min_station[self.first[indices]]+self.min_station[self.last[indices]])
        res = linprog(obj,A_eq=mat,b_eq=np.ones(self.n),bounds=(0,None),method='highs',options={'time_limit':max(.25,min(self.left()/5,5.)), 'threads':1})
        if res.success:
            return res.eqlin.marginals
        return np.full(self.n,64.)

    def block_partition(self, pair_only=False, jitter=0., dual=None, timeout=4.):
        indices = self.block_lp_indices
        if pair_only:
            indices = indices[np.array([len(self.blocks[idx].members)==2 for idx in indices])]
        objective = self.bcost[indices]+8+.18*(self.min_station[self.first[indices]]+self.min_station[self.last[indices]])
        if dual is not None and len(indices)>3500:
            rc = objective - np.r_[dual,0.][self.bmembers[indices]].sum(axis=1)
            ids = np.argpartition(rc, min(len(indices)-1,3300))[:3300]
            if hasattr(self,'seed_partition'):
                ids = np.unique(np.r_[ids,np.flatnonzero(np.isin(indices,self.seed_partition))])
            indices, objective = indices[ids],objective[ids]
        objective += jitter*self.random.normal(size=len(indices))
        mat = self.matrix([self.blocks[idx].members for idx in indices])
        res = milp(objective,integrality=np.ones(len(indices),dtype=np.uint8),bounds=Bounds(0,1),constraints=LinearConstraint(mat,1,1),
                   options={'time_limit':timeout,'mip_rel_gap':.004,'threads':1})
        if res.x is None:
            return None
        selected = indices[res.x > .5]
        if self.valid_partition([self.blocks[idx].mask for idx in selected]):
            return list(map(int,selected))
        return None

    def valid_partition(self, masks, target=None):
        covered = 0
        for mask in masks:
            if covered & mask:
                return False
            covered |= mask
        return covered == (self.allmask if target is None else target)

    def topologies(self, order, charge_penalty=1.1, site_penalty=None):
        ids = np.asarray(order,dtype=int)
        first,last = self.first[ids],self.last[ids]
        number = len(ids)
        prefix = np.cumsum(self.length[ids]+np.r_[0., self.dist[last[:-1],first[1:]]])
        base = np.r_[0.,prefix[:-1]+self.dist[last[:-1],first[1:]]]
        into = self.dist[self.stations[None,:],first[:,None]]
        out = self.dist[last[:,None],self.stations[None,:]]
        size = self.station_count
        cap = self.cap/self.energy + 1e-8
        initial = self.initial/self.energy + 1e-8
        score = np.full((number+1,size),np.inf)
        origin = np.full(score.shape,-1,dtype=int)
        prev = origin.copy()
        if site_penalty is None:
            penalty = np.full(size,charge_penalty)
        else:
            penalty = charge_penalty+site_penalty
        score[0] = np.where(self.begin_station,self.dist[0,self.stations]+penalty,np.inf)
        for boundary in range(1,number+1):
            init_dist = self.dist[0,first[0]]+prefix[boundary-1]+out[boundary-1]
            link = (prefix[boundary-1]-base[:boundary])[:,None,None]+into[:boundary,:,None]+out[boundary-1,None,None,:]
            options = np.where(link <= cap, score[:boundary,:,None]+link,np.inf).reshape(-1,size)
            back = options.argmin(axis=0)
            mins = options[back,np.arange(size)]
            direct = np.where(init_dist<=initial,init_dist,np.inf)
            need_link = mins < direct
            origin[boundary] = np.where(need_link,back//size,-1)
            prev[boundary] = np.where(need_link,back%size,-1)
            score[boundary] = np.minimum(mins,direct)+penalty
        terminal = self.dist[last[-1],self.end]
        final_link = np.empty((number+1,size))
        final_link[:-1] = (prefix[-1]-base)[:,None]+into+terminal
        final_link[-1] = self.dist[self.stations,self.end]
        opts = np.where(final_link+self.reserve/self.energy<=cap,score+final_link,np.inf)
        arg = opts.argmin()
        direct = self.dist[0,first[0]]+prefix[-1]+terminal
        if direct+self.reserve/self.energy <= initial and direct < opts.flat[arg]:
            return ()
        if not np.isfinite(opts.flat[arg]):
            return None
        pos, station = divmod(int(arg),size)
        path = []
        while pos >= 0:
            path.append((pos,int(self.stations[station])))
            pos, station = origin[pos,station],prev[pos,station]
        return tuple(reversed(path))

    def route_parts(self, order, topology):
        by_pos = dict(topology)
        result = []
        for idx in range(len(order)+1):
            if idx in by_pos:
                result.append((0, by_pos[idx]))
            if idx < len(order):
                result.append((1,order[idx]))
        return result

    def route_data(self, order, topology):
        parts = self.route_parts(order,topology)
        charges = []
        visits = {}
        segment_length = []
        node = 0
        length = 0.
        intervals = []
        gap = 0.
        for kind, idx in parts:
            if kind:
                block = self.blocks[idx]
                leg = self.dist[node,block.nodes[0]]
                length += leg+block.length
                gap += leg*self.speed
                intervals.append((0,gap,block.start_lo,block.start_hi))
                gap += block.span
                node = block.nodes[-1]
            else:
                visit = visits.get(idx,0)
                location = self.copy_lists[idx][visit]
                visits[idx] = visit+1
                leg = self.dist[node,location]
                length += leg
                gap += leg*self.speed+self.service[location]
                intervals.append((1,gap,self.lo[location]+self.service[location],self.hi[location]+self.service[location]))
                segment_length.append(length)
                length = 0.
                node = location
        leg = self.dist[node,self.end]
        gap += leg*self.speed
        length += leg
        intervals.append((0,gap,self.lo[self.end],self.hi[self.end]))
        segment_length.append(length)
        needed = np.array(segment_length)*self.energy
        needed[-1] += self.reserve
        remaining = self.initial-needed[0]
        if remaining < -5e-8 or np.max(needed[1:],initial=0)>self.cap+1e-8:
            return None
        for excess in needed[1:]:
            bought = max(0.,excess-remaining)
            charges.append(bought)
            remaining += bought-excess
        return parts, np.array(intervals), np.array(charges), float(sum(segment_length)), needed

    def charge_schedule(self, intervals, amounts, detailed=False):
        duration = amounts/self.charge
        ncharge = len(amounts)
        if ncharge == 0:
            if np.max(np.maximum(self.lo[0]+self.service[0],np.maximum.accumulate(intervals[:,2]-intervals[:,1]))-(intervals[:,3]-intervals[:,1]))>1e-8:
                return None
            return 0., ()
        kind = intervals[:,0].astype(int)
        cp = np.flatnonzero(kind)
        shift = np.r_[0.,np.cumsum(duration)][np.r_[0,np.cumsum(kind[:-1])]]
        base = intervals[:,1]+shift
        lower = intervals[:,2]-base
        lower[cp] = np.maximum(lower[cp],self.knots[0]-base[cp])
        upper = intervals[:,3]-base
        upper[cp] = np.minimum(upper[cp],self.knots[-1]-base[cp]-duration)
        min_delay = np.maximum(self.lo[0]+self.service[0],np.maximum.accumulate(lower))
        max_delay = np.minimum.accumulate(upper[::-1])[::-1]
        if np.any(min_delay>max_delay+1e-8):
            return None
        baseline = base[cp]
        min_delay, max_delay = min_delay[cp],max_delay[cp]
        breakpoints = np.concatenate((min_delay,max_delay, (self.knots[None,:]-baseline[:,None]).ravel(),
                                   (self.knots[None,:]-baseline[:,None]-duration[:,None]).ravel()))
        grid = np.unique(breakpoints[(breakpoints >= min_delay[0]-1e-9)&(breakpoints <= max_delay[-1]+1e-9)])
        times = grid[None,:]+baseline[:,None]
        price = self.bill(times+duration[:,None])-self.bill(times)
        price[(grid[None,:]<min_delay[:,None]-1e-8)|(grid[None,:]>max_delay[:,None]+1e-8)] = np.inf
        dp = price[0].copy()
        if detailed:
            back = []
        for idx in range(1,ncharge):
            prefix = np.minimum.accumulate(dp)
            if detailed:
                arg = np.maximum.accumulate(np.where(dp==prefix,np.arange(len(dp)),-1))
                back.append(arg)
            dp = prefix+price[idx]
        arg = int(np.argmin(dp))
        best = float(dp[arg])
        if not math.isfinite(best):
            return None
        if not detailed:
            return best, ()
        indices = [arg]
        for prev in reversed(back):
            indices.append(prev[indices[-1]])
        indices.reverse()
        return best,tuple(map(float,times[np.arange(ncharge),indices]))

    def solve_topology(self, order, topology, improve=False):
        if topology is None:
            return None
        stations = [station for _,station in topology]
        if any(stations.count(station)>len(self.copy_lists[station]) for station in set(stations)):
            return None
        data = self.route_data(order,topology)
        if data is None:
            return None
        parts,intervals,amounts,length,needed = data
        time_solution = self.charge_schedule(intervals,amounts,True)
        if time_solution is None:
            return None
        best_price, starts = time_solution
        if improve and len(amounts)>=2:
            amounts = amounts.copy()
            for _ in range(2):
                improved = False
                for dest in range(len(amounts)-1):
                    prior_total = self.initial-np.cumsum(needed[:-1])+np.cumsum(amounts)
                    for orig in range(dest+1,len(amounts)):
                        bound = min(amounts[orig],self.cap-max(prior_total[dest:orig]))
                        if bound <= .025:
                            continue
                        for shift in np.unique(np.r_[min(bound,12),min(bound,27),bound]):
                            test = amounts.copy()
                            test[dest] += shift
                            test[orig] -= shift
                            trial = self.charge_schedule(intervals,test,True)
                            if trial is not None and trial[0]<best_price-1e-7:
                                amounts,best_price,starts = test,trial[0],trial[1]
                                prior_total = self.initial-np.cumsum(needed[:-1])+np.cumsum(amounts)
                                improved = True
                                break
                if not improved:
                    break
        mask = 0
        for idx in order:
            block = self.blocks[idx]
            if mask & block.mask:
                return None
            mask |= block.mask
        return Route(tuple(order),mask,self.dc*length+self.rc*float(self.excess[list(order)].sum())+best_price,
                     length,topology,starts,tuple(map(float,amounts)))

    def evaluate(self, order, enrich=False):
        order = tuple(map(int,order))
        old = self.route_cache.get(order,False)
        if old is not False and not enrich:
            return old
        best = old if old else None
        tried = set()
        topo = self.topologies(order)
        tried.add(topo)
        first = self.solve_topology(order,topo,enrich)
        if first is not None and (best is None or first.cost<best.cost):
            best = first
        if enrich or best is None:
            penalties = [(0.,None),(4.,None),(-1.,None)] if enrich else [(3.,None)]
            if topo:
                visit = [station for _,station in topo]
                counts = np.array([visit.count(station) for station in self.stations])
                if (counts > 2).any():
                    penalties += [(1.1,np.maximum(counts-2,0)*delta) for delta in (3.,9.,35.)]
                if enrich:
                    penalties += [(1.1,self.random.uniform(0,spread,self.station_count)) for spread in (3.,5.,7.,10.)]
            for charge_penalty, site_penalty in penalties:
                other = self.topologies(order,charge_penalty,site_penalty)
                if other in tried:
                    continue
                tried.add(other)
                candidate = self.solve_topology(order,other,enrich)
                if candidate is not None and (best is None or candidate.cost<best.cost):
                    best = candidate
        self.route_cache[order] = best
        return best

    def add(self, route):
        if route is None:
            return False
        old = self.routes.get(route.mask)
        if old is None or route.cost < old.cost-1e-7:
            self.routes[route.mask] = route
            return True
        return False

    def route_members(self, mask):
        members = []
        while mask:
            bit = mask & -mask
            members.append(bit.bit_length()-1)
            mask -= bit
        return members

    def allowed(self):
        ids = np.arange(self.end+1)
        row,col = ids[:,None],ids[None,:]
        pickup = (row>0)&(row<=self.n)
        delivery = (col>self.n)&(col<self.cbase)
        station1 = (row>=self.cbase)&(row<self.end)
        station2 = (col>=self.cbase)&(col<self.end)
        location_site = np.full(self.end+1,-1)
        location_site[self.copies] = self.site
        okay = (row != col)&(col!=0)&(row!=self.end)
        okay &= ~(pickup & (col>=self.cbase))
        okay &= ~(((row==0)|station1)&delivery)
        okay &= ~(pickup & (col==row+self.n))
        okay &= ~(station1 & station2 & (location_site[:,None] == location_site[None,:]))
        return okay

    def export(self, routes):
        if len(routes)>self.k or not self.valid_partition([route.mask for route in routes]):
            raise ValueError('Improper route partition')
        length = self.end+1
        d = np.arange(self.n+1,self.cbase)
        pickup = np.maximum(self.lo[self.pax],self.lo[d]-self.service[self.pax]-self.direct)
        delivery = pickup+self.service[self.pax]+self.direct
        ts = np.repeat(self.lo[None,:],self.k,axis=0)
        ts[:,self.pax] = pickup
        ts[:,d] = delivery
        ls = np.zeros(ts.shape)
        bs = np.zeros(ts.shape)
        bs[:,0] = self.initial
        bs[:,self.end] = self.reserve
        allowed = self.allowed()
        arc = np.zeros((self.k,length,length),dtype=bool)
        windows = np.zeros((2,self.k,len(self.copies)))
        windows[:] = ts[:,self.copies] + self.service[self.copies]
        meter_band = np.zeros((*windows.shape,len(self.rates)),dtype=bool)
        meter_value = np.zeros(meter_band.shape)
        for vehicle,route in enumerate(routes):
            origin = 0
            available = ts[vehicle,0]+self.service[0]
            load = 0.
            energy = self.initial
            visits = {}
            charge_idx = 0
            for kind,idx in self.route_parts(route.order,route.topology)+[(2,self.end)]:
                if kind == 0:
                    count = visits.get(idx,0)
                    location = self.copy_lists[idx][count]
                    visits[idx] = count+1
                    nodes = (location,)
                elif kind == 1:
                    nodes = self.blocks[idx].nodes
                else:
                    nodes = (self.end,)
                for node_index, node in enumerate(nodes):
                    arrival = max(self.lo[node],available+self.dtime[origin,node])
                    if kind == 1 and node_index == 0:
                        arrival = max(arrival, self.blocks[idx].start_lo)
                    arc[vehicle,origin,node] = True
                    en = self.energy*self.dist[origin,node]
                    energy -= en
                    ts[vehicle,node] = arrival
                    ls[vehicle,node] = load
                    bs[vehicle,node] = max(energy,0.)
                    available = arrival+self.service[node]
                    if kind == 0:
                        begin = max(available,route.starts[charge_idx])
                        amount = route.amounts[charge_idx]
                        finish = begin+amount/self.charge
                        energy += amount
                        available = finish
                        local = node-self.cbase
                        for side,value in enumerate((begin,finish)):
                            band = int(np.clip(np.searchsorted(self.knots,value,side='right')-1,0,len(self.rates)-1))
                            windows[side,vehicle,local] = value
                            meter_band[side,vehicle,local,band] = True
                            meter_value[side,vehicle,local,band] = self.bill(value)
                        charge_idx += 1
                    load += self.load[node]
                    origin = node
        ride = ts[:,d]-ts[:,self.pax]-self.service[self.pax]
        excess = np.maximum(0.,(ride-self.direct).max(axis=0))
        self.validate(arc,allowed,ts,ls,bs,windows,meter_band,meter_value,excess)
        distance = float((arc.sum(axis=0)*self.dist).sum())
        charging = float(meter_value[1].sum()-meter_value[0].sum())
        objective = self.dc*distance+self.rc*float(excess.sum())+charging
        if abs(sum(route.cost for route in routes)-objective)>1e-4:
            raise ValueError(('Computed objective differs from route objective',objective,sum(route.cost for route in routes)))
        if objective < self.best_value-1e-7:
            buffer = io.BytesIO()
            np.savez_compressed(buffer,x=arc[:,allowed],T=ts,L=ls,B=bs,R=excess,SF=windows,meter_band=meter_band,meter_value=meter_value)
            document = {'npz_base64':base64.b64encode(buffer.getvalue()).decode('ascii'),'objective':objective}
            temporary = self.output.with_name(self.output.name+'.partial')
            temporary.write_text(json.dumps(document,separators=(',',':')))
            temporary.replace(self.output)
            self.best_value = objective
            self.best = list(routes)
            log('incumbent',round(objective,7),'vehicles',len(routes),'distance',round(distance,3),'excess',round(float(excess.sum()),3),
                'charge',round(charging,3),'pool',len(self.routes),'seconds left',round(self.left(),2))
            return True
        return False

    def validate(self, arc, allowed, ts, ls, bs, windows, meter_band, meter_value, excess):
        tolerance = 1e-6
        allowance = self.conf['big_m']
        incoming = arc.sum(axis=1)
        outgoing = arc.sum(axis=2)
        p,d = self.pax,self.pax+self.n
        assert not arc[:,~allowed].any()
        assert np.array_equal(incoming[:,1:self.end],outgoing[:,1:self.end])
        assert (incoming[:,np.r_[p,d]].sum(axis=0)==1).all()
        assert (incoming[:,self.copies]<=1).all()
        assert (outgoing[:,0]<=1).all() and np.array_equal(outgoing[:,0],incoming[:,self.end])
        assert np.array_equal(outgoing[:,p],incoming[:,d])
        assert (ts>=self.lo-tolerance).all() and (ts<=self.hi+tolerance).all() and (ts>=-tolerance).all()
        ride = ts[:,d]-ts[:,p]-self.service[p]
        assert (ride>=self.direct-tolerance).all() and (ride+self.service[d]<=self.rho+tolerance).all()
        assert (ride-self.direct <= excess+tolerance).all() and (excess>=0).all()
        assert (ls>=-tolerance).all() and (ls<=self.conf['capacity']+tolerance).all()
        assert (ls[:,np.r_[0,self.copies,self.end]]==0).all()
        assert (bs>=-tolerance).all() and (bs[:,0]==self.initial).all() and (bs[:,self.end]>=self.reserve-tolerance).all()
        begin,finish = windows
        assert (begin>=ts[:,self.copies]+self.service[self.copies]-tolerance).all() and (finish>=begin-tolerance).all()
        gains = (finish-begin)*self.charge
        assert (bs[:,self.copies]+gains<=self.cap+tolerance).all()
        assert (meter_band.sum(axis=-1)==incoming[None,:,self.copies]).all()
        active_allowance = allowance*(~meter_band)
        assert (windows[:,:,:,None]>=self.knots[:-1]-active_allowance-tolerance).all()
        assert (windows[:,:,:,None]<=self.knots[1:]+active_allowance+tolerance).all()
        cumulative = self.prefix_bill[:-1]+self.rates*(windows[:,:,:,None]-self.knots[:-1])
        assert (np.abs(cumulative-meter_value)<=active_allowance+tolerance).all()
        assert (meter_value>=-tolerance).all() and (meter_value<=allowance*meter_band+tolerance).all()
        assert (meter_value<=self.prefix_bill[1:]+tolerance).all()
        assert (meter_value[1].sum(axis=-1)>=meter_value[0].sum(axis=-1)-tolerance).all()
        nodes = np.arange(self.end+1)
        distinct = nodes[:,None]!=nodes[None,:]
        load_scope = distinct & (nodes[:,None]!=self.end)&(nodes[None,:]!=0)
        battery_scope = distinct & (nodes[None,:]!=0) & (~np.isin(nodes,self.copies)[:,None] | ~np.isin(nodes,d)[None,:])
        finish_dest = np.r_[p,self.copies,self.end]
        for vehicle in range(self.k):
            residual = allowance*(~arc[vehicle])+tolerance
            assert ((ts[vehicle,:,None]+self.service[:,None]+self.dtime-ts[vehicle,None,:])[distinct]<=residual[distinct]).all()
            lresid = ls[vehicle,:,None]+self.load[:,None]-ls[vehicle,None,:]
            assert (np.abs(lresid[load_scope])<=residual[load_scope]).all()
            bresid = bs[vehicle,:,None]-self.dist*self.energy-bs[vehicle,None,:]
            bresid[self.copies,:] += gains[vehicle,:,None]
            assert (np.abs(bresid[battery_scope])<=residual[battery_scope]).all()
            indexed = np.ix_(self.copies,finish_dest)
            f_res = finish[vehicle,:,None]+self.dtime[indexed]-ts[vehicle,finish_dest]
            different = distinct[indexed]
            assert (f_res[different]<=residual[indexed][different]).all()

    def merge_partition(self, selected, target=9, randomize=0.):
        groups = []
        for idx in selected:
            candidates = self.group_blocks[self.blocks[idx].mask]
            route = min((value for candidate in candidates if (value:=self.evaluate((candidate,))) is not None),key=lambda item:item.cost,default=None)
            if route is None:
                return None
            self.add(route)
            groups.append(route)
        while len(groups)>target and self.left()>8:
            n = len(groups)
            first = np.array([self.first[route.order[0]] for route in groups])
            last = np.array([self.last[route.order[-1]] for route in groups])
            delta = self.dist[last[:,None],first[None,:]]-self.start_dist[first][None,:]-self.finish_dist[last][:,None]
            sizes = np.array([sum(len(self.blocks[idx].members) for idx in route.order) for route in groups])
            time_approx = np.array([route.distance*(self.speed+self.energy/self.charge)+sum(self.span[idx]-self.length[idx]*self.speed for idx in route.order) for route in groups])
            combined = time_approx[:,None]+time_approx[None,:]
            delta += np.maximum((combined-580)*.075,0)
            delta += (sizes[:,None]+sizes[None,:])*.13
            if randomize:
                delta += self.random.normal(0,randomize,delta.shape)
            np.fill_diagonal(delta,np.inf)
            take = min(n*(n-1),20 if n>self.k else 38)
            numbers = np.argpartition(delta.ravel(),take-1)[:take]
            best = None
            best_pair = None
            best_delta = np.inf
            for encoded in numbers:
                head,tail = divmod(int(encoded),n)
                merged = self.evaluate(groups[head].order+groups[tail].order)
                if merged is None:
                    continue
                self.add(merged)
                saved = merged.cost-groups[head].cost-groups[tail].cost
                saved += max(0.,(combined[head,tail]-660)*.045)
                if saved<best_delta:
                    best,best_pair,best_delta = merged,(head,tail),saved
            if best is None and n>self.k:
                for encoded in np.argsort(delta.ravel())[:min(500,n*(n-1))]:
                    head,tail = divmod(int(encoded),n)
                    best = self.evaluate(groups[head].order+groups[tail].order)
                    if best is not None:
                        best_pair = head,tail
                        self.add(best)
                        break
            if best is None or (n<=self.k and best_delta>8.):
                break
            head,tail = best_pair
            groups = [route for idx,route in enumerate(groups) if idx not in (head,tail)] + [best]
            if len(groups)==self.k and self.best is None:
                self.export(groups)
        if len(groups)<=self.k:
            self.export(groups)
            return groups
        return None

    def master_lp(self, routes, target=None, vehicle_limit=None, timeout=8.):
        members = [self.route_members(route.mask) for route in routes]
        mat = self.matrix(members)
        equality = np.ones(self.n) if target is None else np.array([(target>>idx)&1 for idx in range(self.n)],dtype=float)
        ub = np.ones((1,len(routes)))
        objective = np.array([route.cost for route in routes])
        res = linprog(objective,A_eq=mat,b_eq=equality,A_ub=ub,b_ub=[vehicle_limit or self.k],bounds=(0,None),method='highs',options={'time_limit':timeout,'threads':1})
        if not res.success:
            return None, None, None
        return res.eqlin.marginals, res.x, res.fun

    def master_mip(self, options, seed, target=None, vehicle_limit=None, timeout=8., dual=None):
        if self.left()<4 or not options:
            return seed
        vehicle_limit = vehicle_limit or self.k
        target = self.allmask if target is None else target
        seed_ids = {route.mask for route in seed} if seed else set()
        if len(options)>1950:
            if dual is None:
                dual,_,_ = self.master_lp(options,target,vehicle_limit,timeout=min(2.,timeout*.2))
            if dual is not None:
                deficit = np.array([route.cost-dual[self.route_members(route.mask)].sum() for route in options])
            else:
                deficit = np.array([route.cost/route.mask.bit_count() for route in options])
            mandatory = [idx for idx,route in enumerate(options) if route.mask in seed_ids]
            deficit[mandatory] = -1e6
            take = np.argpartition(deficit,1949)[:1950]
            options = [options[idx] for idx in take]
        reduced_members = self.route_members(target)
        reverse = {member:idx for idx,member in enumerate(reduced_members)}
        lists = [[reverse[member] for member in self.route_members(route.mask)]+[len(reduced_members)] for route in options]
        mat = self.matrix(lists,total_rows=len(reduced_members)+1)
        costs = np.array([route.cost for route in options])
        lower = np.r_[np.ones(len(reduced_members)),0.]
        upper = np.r_[np.ones(len(reduced_members)), float(vehicle_limit)]
        try:
            import gurobipy as gp
            if self.model_env is None:
                self.model_env = gp.Env(empty=True)
                self.model_env.setParam('OutputFlag',0)
                self.model_env.setParam('Threads',2)
                self.model_env.start()
            with gp.Model(env=self.model_env) as model:
                model.Params.TimeLimit = max(.1,min(timeout,self.left()-3.))
                model.Params.MIPGap = .0001
                variable = model.addMVar(len(options),vtype=gp.GRB.BINARY,obj=costs)
                model.addMConstr(mat[:-1],variable,'=',lower[:-1])
                model.addMConstr(mat[-1:],variable,'<',upper[-1:])
                if seed_ids:
                    variable.Start = np.array([float(route.mask in seed_ids) for route in options])
                model.optimize()
                if model.SolCount == 0:
                    return seed
                solution = variable.X
        except Exception as err:
            log('master fallback',str(err))
            res = milp(costs,integrality=np.ones(len(costs),dtype=np.uint8),bounds=Bounds(0,1), constraints=LinearConstraint(mat,lower,upper),
                       options={'time_limit':max(.1,min(timeout,self.left()-3.)),'mip_rel_gap':.0002,'threads':1})
            if res.x is None:
                return seed
            solution = res.x
        selected = [route for route,value in zip(options,solution) if value>.5]
        if not self.valid_partition([route.mask for route in selected],target) or len(selected)>vehicle_limit:
            return seed
        if seed and sum(route.cost for route in selected)>sum(route.cost for route in seed)+1e-6:
            return seed
        return selected

    def make_links(self):
        via = np.min(self.dist[:,self.stations,None]+self.dist[self.stations,:][None,:,:],axis=1)
        self.viadist = via
        self.link = self.dist + .28*(via-self.dist)

    def beam_search(self, dual, active=None, width=300, branch=36, depth=14, tracks=34, noise=0., bias=0., local=False):
        if self.left()<8:
            return 0
        if active is None:
            used = np.arange(len(self.blocks))
        else:
            used = np.flatnonzero(((self.bm[:,0]&~active[0])==0)&((self.bm[:,1]&~active[1])==0))
        if not len(used):
            return 0
        start_nodes,end_nodes = self.first[used],self.last[used]
        request_value = np.r_[dual,0.][self.bmembers[used]].sum(axis=1)
        block_val = self.bcost[used]-request_value+bias
        if noise:
            block_val = block_val+self.random.normal(0.,noise,len(used))
        pair_cost = self.link[self.n+1:self.cbase,start_nodes]*self.proxy+block_val
        branch = min(branch,len(used))
        neighbors = np.argpartition(pair_cost,branch-1,axis=1)[:,:branch]
        edges = np.take_along_axis(pair_cost,neighbors,axis=1)
        start = self.start_dist[start_nodes]
        end = self.finish_dist[end_nodes]
        btime = self.span[used] + self.length[used]*self.energy/self.charge
        values = self.proxy*start+block_val
        estim = start*(self.speed+self.energy/self.charge)+btime
        masks = self.bm[used]
        paths = np.arange(len(used))[:,None]
        last_nodes = end_nodes
        end_cost = self.proxy*end
        incr = 0
        for layer in range(depth):
            if self.left()<7:
                break
            rank = values + end_cost[paths[:,-1]] + np.maximum(estim-590.,0.)*.082
            is_good = (estim + end[paths[:,-1]]*(self.speed+self.energy/self.charge)) < 1020
            rank = np.where(is_good,rank,np.inf)
            count = min(len(rank),width*4)
            take = np.argpartition(rank,count-1)[:count]
            take = take[np.argsort(rank[take],kind='stable')]
            take = take[np.isfinite(rank[take])]
            if not len(take):
                break
            colmask = np.column_stack((masks[take],last_nodes[take].astype(np.uint64)))
            _,first_idx = np.unique(colmask,axis=0,return_index=True)
            take = take[np.sort(first_idx)]
            if len(take)>width:
                take = take[:width]
            inspected = set()
            add_attempts = 0
            for chosen in take:
                tag = int(masks[chosen,0])+(int(masks[chosen,1])<<64)
                if tag in inspected:
                    continue
                inspected.add(tag)
                path = tuple(map(int,used[paths[chosen]]))
                if path in self.route_cache:
                    continue
                old = self.routes.get(tag)
                if old is not None and not local:
                    bound = rank[chosen]-max(estim[chosen]-590.,0.)*.082+float(request_value[paths[chosen]].sum())
                    if bound > old.cost+9.+noise*3.:
                        continue
                if self.add(self.evaluate(path)):
                    incr += 1
                add_attempts += 1
                if add_attempts>=tracks:
                    break
            if layer+1==depth:
                break
            masks,paths,last_nodes,values,estim = masks[take],paths[take],last_nodes[take],values[take],estim[take]
            new_cols = neighbors[last_nodes-self.n-1]
            edge_val = edges[last_nodes-self.n-1]
            new_masks = self.bm[used[new_cols]]
            valid = ~((masks[:,None,:]&new_masks)!=0).any(axis=-1)
            new_time = estim[:,None]+self.dist[last_nodes[:,None],start_nodes[new_cols]]*(self.speed+self.energy/self.charge)+btime[new_cols]
            valid &= new_time < 960
            row,col = np.nonzero(valid)
            if not len(row):
                break
            new_block = new_cols[row,col]
            paths = np.column_stack((paths[row],new_block))
            masks = masks[row]|new_masks[row,col]
            values = values[row]+edge_val[row,col]
            estim = new_time[row,col]
            last_nodes = end_nodes[new_block]
        return incr

    def block_sum(self, order):
        mask = 0
        for idx in order:
            mask |= self.blocks[idx].mask
        return mask

    def fixed_proxy(self, order):
        if not order:
            return 0.
        cost = self.start_dist[self.first[order[0]]] + self.finish_dist[self.last[order[-1]]]
        cost += sum(self.link[self.last[head],self.first[tail]] for head,tail in zip(order,order[1:]))
        return cost*self.proxy+sum(self.bcost[idx] for idx in order)

    def propose_order(self, route, limit=24):
        order = route.order
        count = len(order)
        options = set()
        for left in range(count):
            piece = (order[left],)
            shortened = order[:left]+order[left+1:]
            for right in range(count):
                if left != right:
                    options.add(shortened[:right]+piece+shortened[right:])
                if left < right:
                    options.add(order[:left]+(order[right],)+order[left+1:right]+(order[left],)+order[right+1:])
            for other in self.group_blocks[self.blocks[order[left]].mask]:
                if other != order[left]:
                    options.add(order[:left]+(other,)+order[left+1:])
        ranking = sorted(options,key=self.fixed_proxy)[:limit]
        best = route
        for candidate in ranking:
            test = self.evaluate(candidate)
            self.add(test)
            if test is not None and test.cost < best.cost-1e-7:
                best = test
        return best

    def repair_paths(self, candidates, compact, sizes, passengers, prefix, suffix, dual, full, width):
        count = len(candidates)
        if not count:
            return {}
        start_nodes = self.first[candidates]
        end_nodes = self.last[candidates]
        if prefix:
            enter = self.link[self.last[prefix[-1]],start_nodes]
        else:
            enter = self.start_dist[start_nodes]
        if suffix:
            leave = self.link[end_nodes,self.first[suffix[0]]]
        else:
            leave = self.finish_dist[end_nodes]
        middle = self.link[end_nodes[:,None],start_nodes[None,:]]*self.proxy
        raw_cost = self.bcost[candidates]-np.r_[dual,0.][self.bmembers[candidates]].sum(axis=1)
        middle += raw_cost[None,:]
        bucket = [list() for _ in range(passengers+1)]
        for size in np.unique(sizes):
            selection = np.flatnonzero(sizes==size)
            paths = np.full((len(selection),passengers//2),-1,dtype=np.int16)
            paths[:,0] = selection
            bucket[size].append((paths,selection,compact[selection],enter[selection]*self.proxy+raw_cost[selection]))
        completed = {}
        whole = (1<<passengers)-1
        for served in range(2,passengers+1):
            if not bucket[served]:
                continue
            if self.left()<7:
                return completed
            path, last, used, score = map(np.concatenate,zip(*bucket[served]))
            eval_cost = score+leave[last]*self.proxy
            take = min(len(score),width*(6 if served==passengers else 3))
            selected = np.argpartition(eval_cost,take-1)[:take]
            selected = selected[np.argsort(eval_cost[selected],kind='stable')]
            keys = used[selected].astype(np.uint64)*np.uint64(self.end+1)+end_nodes[last[selected]].astype(np.uint64)
            _, representatives = np.unique(keys,return_index=True)
            selected = selected[np.sort(representatives)[:width]]
            if full and served==passengers:
                completed[whole] = [(float(eval_cost[idx]),tuple(map(int,candidates[path[idx][path[idx]>=0]]))) for idx in selected[:80]]
                return completed
            if not full:
                for idx in selected:
                    key = int(used[idx])
                    if key == whole:
                        continue
                    entry = completed.setdefault(key,[])
                    if len(entry)<3:
                        entry.append((float(eval_cost[idx]),tuple(map(int,candidates[path[idx][path[idx]>=0]]))))
            if served+2>passengers or (not full and served+2>=passengers):
                continue
            last,used,score,path = last[selected],used[selected],score[selected],path[selected]
            eligible = (used[:,None]&compact[None,:])==0
            if not full:
                eligible &= (served+sizes[None,:] <= passengers-2)
            row,col = np.nonzero(eligible)
            if not len(row):
                continue
            next_size = served+sizes[col]
            value = score[row]+middle[last[row],col]
            completion = value+leave[col]*self.proxy
            for size in np.unique(next_size):
                idx = np.flatnonzero(next_size==size)
                upto = width*4
                if len(idx)>upto:
                    idx = idx[np.argpartition(completion[idx],upto-1)[:upto]]
                origin, nxt = row[idx],col[idx]
                order = path[origin].copy()
                first_empty = (order>=0).sum(axis=1)
                order[np.arange(len(order)),first_empty] = nxt
                bucket[size].append((order,nxt,used[origin]|compact[nxt],value[idx]))
        return completed

    def hole_neighbors(self, routes, holes, dual, width=330):
        selected = [routes[where] for where,_,_ in holes]
        fixed = [(route.order[:start],route.order[finish:]) for route,(_,start,finish) in zip(selected,holes)]
        removed = [self.block_sum(route.order[start:finish]) for route,(_,start,finish) in zip(selected,holes)]
        target = sum(removed)
        members = self.route_members(target)
        if not members or len(members)>22:
            return None
        active = words([target])[0]
        candidates = np.flatnonzero(((self.bm[:,0]&~active[0])==0)&((self.bm[:,1]&~active[1])==0))
        if not len(candidates):
            return None
        lookup = np.zeros(self.n+1,dtype=np.uint32)
        lookup[members]=np.uint32(1)<<np.arange(len(members),dtype=np.uint32)
        member_array = self.bmembers[candidates]
        compact = lookup[member_array].sum(axis=1,dtype=np.uint32)
        sizes = (member_array!=self.n).sum(axis=1)
        whole = (1<<len(members))-1
        proposals = []
        if len(holes)==1:
            best_paths = self.repair_paths(candidates,compact,sizes,len(members),*fixed[0],dual,True,width)
            proposals = [(score,(part,)) for score,part in best_paths.get(whole,())]
        else:
            pairs = [self.repair_paths(candidates,compact,sizes,len(members),*fragment,dual,False,width) for fragment in fixed]
            for cover, vals in pairs[0].items():
                other = whole^cover
                if other not in pairs[1]:
                    continue
                proposals.extend((score1+score2,(part1,part2)) for score1,part1 in vals for score2,part2 in pairs[1][other])
        proposals.sort(key=lambda item:item[0])
        best, best_cost = None,np.inf
        for _,sequence in proposals[:38 if len(holes)==1 else 51]:
            order = [left+part+right for (left,right),part in zip(fixed,sequence)]
            if any(not path for path in order) or all(path==base.order for path,base in zip(order,selected)):
                continue
            new_routes = [self.evaluate(path) for path in order]
            if any(route is None for route in new_routes):
                continue
            cost = sum(route.cost for route in new_routes)
            if cost < best_cost-1e-7:
                best_cost = cost
                best = new_routes
        if best:
            for route in best:
                self.add(route)
            changed = list(routes)
            for (vehicle,_,_),route in zip(holes,best):
                changed[vehicle] = route
            return changed
        return None

    def pick_holes(self, routes, mode):
        def window(route, size):
            size = min(size,len(route.order))
            start = int(self.random.integers(0,len(route.order)-size+1))
            return start,start+size
        if mode == 0 or len(routes)==1:
            vehicle = int(self.random.integers(len(routes)))
            size = int(self.random.choice([2,3,3,4,4,5]))
            return [(vehicle,*window(routes[vehicle],size))]
        vehicle = int(self.random.integers(len(routes)))
        size = int(self.random.choice([1,2,2,3]))
        first, last = window(routes[vehicle],size)
        removed = routes[vehicle].order[first:last]
        members = np.array(self.route_members(self.block_sum(removed)))+1
        weight = np.full(len(routes),np.inf)
        for idx,route in enumerate(routes):
            if idx != vehicle:
                other = np.array(self.route_members(route.mask))+1
                close = self.dist[members[:,None],other[None,:]]+self.dist[members[:,None]+self.n,other[None,:]+self.n]
                weight[idx] = float(close.min())+self.random.uniform(0.,17.)
        second = int(weight.argmin())
        other_order = routes[second].order
        size2 = min(int(self.random.choice([1,2,2,3])),len(other_order))
        for j in range(len(other_order)-size2+1):
            links = other_order[j:j+size2]
            other = np.array(self.route_members(self.block_sum(links)))+1
            close = self.dist[members[:,None],other[None,:]]+self.dist[members[:,None]+self.n,other[None,:]+self.n]
            yield_score = float(close.min())*.68+float(close.min(axis=1).mean())*.32+self.random.uniform(0.,15.)
            if j == 0 or yield_score < best_score:
                best_score,begin = yield_score,j
        return [(vehicle,first,last),(second,begin,begin+size2)]

    def repair_search(self, state, dual, iterations, round_no):
        if self.left()<10:
            return self.best if state is None else state
        if not state:
            state = list(self.best)
        if round_no%31==0 or sum(route.cost for route in state)>self.best_value+70.:
            state = list(self.best)
        recent = float(sum(route.cost for route in state))
        for trial in range(iterations):
            if self.left()<9:
                break
            mode = trial%4
            if mode == 3:
                idx = int(self.random.integers(len(state)))
                change = list(state)
                change[idx] = self.propose_order(state[idx],limit=22)
            else:
                holes = self.pick_holes(state,mode)
                guide = dual+self.random.normal(0.,1.6,self.n)
                change = self.hole_neighbors(state,holes,guide,width=230 if len(holes)==1 else 320)
            if not change:
                continue
            value = sum(route.cost for route in change)
            temperature = 1.8+(round_no%31)/31*5.0 if self.left()>150 else .65
            movement = value-recent
            if movement<-.000001 or (movement>1e-6 and movement<16. and self.random.random()<math.exp(-movement/temperature)):
                state, recent = change, value
                if value < self.best_value-1e-6:
                    self.export(state)
        return state

    def reduce_pool(self, dual):
        incumbent = {route.mask for route in self.best}
        records = list(self.routes.values())
        prices = np.asarray([route.cost-dual[self.route_members(route.mask)].sum() for route in records])
        for idx,route in enumerate(records):
            if route.mask in incumbent:
                prices[idx] = -1e6
        keep = np.argpartition(prices,15999)[:16000]
        self.routes = {records[idx].mask:records[idx] for idx in keep}
        if len(self.route_cache)>80000:
            self.route_cache = {route.order:route for route in self.routes.values()}

    def exact_charge(self, route, timeout):
        if not route.topology or self.left()<4.:
            return route
        if route in self.charge_cache:
            return self.charge_cache[route]
        result = route
        data = self.route_data(route.order,route.topology)
        if data is None:
            return route
        parts,intervals,_,length,needed = data
        try:
            import gurobipy as gp
            if self.model_env is None:
                self.model_env = gp.Env(empty=True)
                self.model_env.setParam('OutputFlag',0)
                self.model_env.setParam('Threads',2)
                self.model_env.start()
            with gp.Model(env=self.model_env) as model:
                model.Params.TimeLimit = min(timeout,max(.1,self.left()-3.))
                model.Params.MIPGap = .00001
                model.Params.FeasibilityTol = 1e-8
                model.Params.Seed = 8928
                count = len(route.amounts)
                stamps = model.addVars(len(intervals),lb=list(intervals[:,2]),ub=list(intervals[:,3]))
                finish = model.addVars(count,lb=float(self.knots[0]),ub=float(self.knots[-1]))
                starts = []
                bill_start = model.addVars(count,ub=float(self.prefix_bill[-1]),obj=-1.)
                bill_finish = model.addVars(count,ub=float(self.prefix_bill[-1]),obj=1.)
                fill = gp.LinExpr(self.initial-float(needed[0]))
                prev,elapsed = None,0.
                time_stamp = self.lo[0]+self.service[0]
                copy_index = 0
                for idx,(kind,gap,lower,upper) in enumerate(intervals):
                    stamp = stamps[idx]
                    if prev is None:
                        model.addConstr(stamp >= float(gap)+self.lo[0]+self.service[0])
                    else:
                        model.addConstr(stamp >= prev+float(gap-elapsed))
                    time_stamp = max(time_stamp+float(gap-elapsed),lower)
                    elapsed = gap
                    prev = stamp
                    if not kind:
                        stamp.Start = time_stamp
                        continue
                    starts.append(stamp)
                    stamp.LB = max(stamp.LB,float(self.knots[0]))
                    stamp.UB = min(stamp.UB,float(self.knots[-1]))
                    fin = finish[copy_index]
                    model.addConstr(fin>=stamp)
                    fill += self.charge*(fin-stamp)
                    model.addConstr(fill <= self.cap)
                    fill -= float(needed[copy_index+1])
                    model.addConstr(fill >= 0)
                    model.addGenConstrPWL(stamp,bill_start[copy_index],self.knots.tolist(),self.prefix_bill.tolist())
                    model.addGenConstrPWL(fin,bill_finish[copy_index],self.knots.tolist(),self.prefix_bill.tolist())
                    time_stamp = max(time_stamp,route.starts[copy_index])
                    stamp.Start = time_stamp
                    bill_start[copy_index].Start = float(self.bill(time_stamp))
                    time_stamp += route.amounts[copy_index]/self.charge
                    fin.Start = time_stamp
                    bill_finish[copy_index].Start = float(self.bill(time_stamp))
                    copy_index += 1
                    prev = fin
                model.optimize()
                if model.SolCount:
                    solution = np.array([stamp.X for stamp in starts])
                    terminal = np.array([finish[idx].X for idx in range(count)])
                    purchases = np.maximum(0.,terminal-solution)*self.charge
                    actual = float(np.sum(self.bill(terminal)-self.bill(solution)))+self.dc*length+self.rc*float(self.excess[list(route.order)].sum())
                    if actual<route.cost-1e-6:
                        result = Route(route.order,route.mask,actual,route.distance,route.topology,tuple(solution),tuple(purchases))
        except Exception as err:
            log('charging refinement skipped:',str(err))
        self.charge_cache[route] = result
        return result

    def explore_stations(self, route):
        best = route
        count = len(route.order)
        topology = route.topology
        for event,(boundary,location) in enumerate(topology):
            if self.left()<9:
                break
            without = topology[:event]+topology[event+1:]
            left = without[event-1][0]+1 if event else 0
            right = without[event][0]-1 if event<len(without) else count
            for dest in range(max(left,boundary-1),min(right,boundary+1)+1):
                origin = 0 if dest==0 else self.last[route.order[dest-1]]
                end = self.end if dest==count else self.first[route.order[dest]]
                rank = self.dist[origin,self.stations]+self.dist[self.stations,end]
                for choice in self.stations[np.argsort(rank)[:6]]:
                    alternate = without[:event]+((dest,int(choice)),)+without[event:]
                    if alternate==topology:
                        continue
                    test = self.solve_topology(route.order,alternate,False)
                    if test is not None and test.cost<best.cost+5.:
                        test = self.solve_topology(route.order,alternate,True)
                        if test is not None and test.cost<best.cost-1e-7:
                            best = test
        return best

    def enrich_incumbent(self, exact=False):
        if not self.best:
            return
        improved = []
        for route in self.best:
            better = self.evaluate(route.order,enrich=True) if self.left()>6 else route
            if better is None or better.cost>route.cost:
                better = route
            if exact and self.left()>8:
                better = self.explore_stations(better)
                better = self.exact_charge(better, min(2.2, max(.15,(self.left()-6)/len(self.best))))
            improved.append(better)
            self.add(better)
        self.export(improved)

    def run(self):
        budget = self.left()
        self.make_blocks(5 if budget>=250 else (4 if budget>=100 else 3))
        self.make_links()
        dual = self.block_duals()
        base_dual = dual.copy()
        self.seed_partition = self.block_partition(pair_only=True,timeout=max(1.,min(5.,self.left()/8)))
        partition = self.block_partition(dual=dual,timeout=max(1.,min(8.,self.left()/7)))
        for trial in (partition,self.seed_partition):
            if trial is not None and self.left()>7:
                self.merge_partition(trial,target=8,randomize=0. if trial is partition else 1.2)
            if self.best:
                break
        if self.best is None:
            raise RuntimeError('Could not construct a full feasible route partition')
        self.enrich_incumbent()
        next_mip = 0.
        round_no = 0
        target_rounds = 10000
        old_dual = dual
        state = None
        while self.left()>(27 if budget>=100 else 12) and round_no<target_rounds:
            round_no += 1
            pool = list(self.routes.values())
            if len(pool)>23000 and round_no%8==0:
                self.reduce_pool(old_dual)
                pool = list(self.routes.values())
            if round_no == 1 or round_no%3==0:
                dual, frac, lb = self.master_lp(pool,timeout=min(self.left()/6,4.))
            else:
                dual, frac, lb = old_dual, None, None
            if dual is None:
                dual = old_dual
            else:
                old_dual = dual
            weight = (.32 if round_no<=4 else min(.55,(round_no%9)*.063))
            adjusted = (1.-weight)*dual+weight*base_dual
            if round_no % 4 == 1:
                adjusted += self.random.normal(0.,1.7,self.n)
            if round_no % 7 == 3 and self.left()>45 and round_no<55:
                extra = self.block_partition(dual=adjusted, jitter=3.+round_no%8, timeout=min(2.2,self.left()/12))
                if extra:
                    self.merge_partition(extra,target=8,randomize=2.6)
            if round_no <= 10 or round_no%3 == 0:
                self.beam_search(adjusted,width=380 if budget>=240 else 235,branch=52,depth=13,
                                 tracks=34 if budget>=150 else 24,noise=(round_no%6)*.45,bias=(round_no%5-2)*.90)
            if time.monotonic()>=next_mip or len(self.routes)<1600:
                selected = self.master_mip(list(self.routes.values()),self.best,timeout=min(9.,self.left()/8),dual=dual)
                if selected and self.export(selected):
                    self.enrich_incumbent()
                    state = list(self.best)
                next_mip = time.monotonic()+max(4., min(24., round_no*.8))
                if round_no % 5 == 0 or round_no <= 4:
                    log('search',round_no,'pool',len(self.routes),'restricted LP',None if lb is None else round(lb,4))
            if self.left()>25 and round_no>=5:
                if round_no%5==1:
                    self.neighborhood(round_no,dual)
                state = self.repair_search(state,dual,9 if budget>=150 else 4,round_no)
        self.enrich_incumbent(exact=True)

    def neighborhood(self, round_no, dual):
        routes = self.best
        if not routes:
            return
        if round_no%4==1:
            count = min(len(routes),3)
        elif round_no%4==2:
            count = min(len(routes),4)
        else:
            count = min(len(routes),2)
        selected = list(map(int,self.random.choice(len(routes),size=count,replace=False)))
        original = [routes[idx] for idx in selected]
        target = sum(route.mask for route in original)
        members = self.route_members(target)
        guide = dual.copy()
        guide[members] += self.random.normal(1.1,2.9,len(members))
        self.beam_search(guide,active=words([target])[0],width=360,branch=60,depth=13,tracks=35,noise=.6,local=True,bias=-.3)
        options = [route for cover,route in self.routes.items() if cover & target == cover]
        improved = self.master_mip(options,original,target=target,vehicle_limit=self.k-len(routes)+len(original),timeout=min(3.,self.left()/12),dual=guide)
        if improved:
            untouched = [route for idx,route in enumerate(routes) if idx not in selected]
            if self.export(untouched+improved):
                self.enrich_incumbent()


def main():
    started = time.monotonic()
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    warnings.filterwarnings('ignore', message='Unrecognized options detected:', category=OptimizeWarning)
    warnings.filterwarnings('ignore', message='Unrecognized options detected:', category=RuntimeWarning)
    reserve = min(19.,max(2.,.022*seconds))
    solver = Solver(sys.argv[1],sys.argv[2],started+seconds-reserve)
    try:
        solver.run()
    except Exception as err:
        if solver.best is None:
            raise
        log('Search stopped; keeping the last validated incumbent:', type(err).__name__, str(err))
    if solver.best is None:
        raise RuntimeError('No solution was exported')
    log('final objective',round(solver.best_value,9))


if __name__ == '__main__':
    main()

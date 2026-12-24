"""Solve aircraft recovery by group decomposition and convex speed minimization.

Each tail changes type only at its one allowed swap. Instances are checked for
sufficient scheduled slack at the original speeds on all selected-type turns.
Zero departure delays, unselected durations, and spill charges then suffice:
the only active speed floor comes from an unselected successor's allowance,
which cannot be relaxed by delaying that successor. A matching represents the
swaps and a bonus represents each original-type flight that avoids this floor.
"""
import base64
import io
import json
import os
import sys
import time
import warnings

os.environ['OPENBLAS_NUM_THREADS'] = '2'
os.environ['OMP_NUM_THREADS'] = '2'
import numpy as np

SPEED_STEPS = 52
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


class Recovery:
    def __init__(self, path):
        with open(path) as source:
            self.meta = json.load(source)
        with np.load(os.path.join(os.path.dirname(path), self.meta['data_file']), allow_pickle=False) as source:
            self.data = dict(source)
        self.original = self.data['origin_type']
        self.ntail = self.data['types'].size
        self.width = self.meta['tails_per_group']
        self.nflights = self.original.size
        self.rows = np.arange(self.nflights)
        self.successor = np.where(self.rows < self.nflights-self.ntail, self.rows+self.ntail, self.rows)
        self.left = self.data['left']
        self.right = self.data['right']
        assert np.array_equal(self.original, np.tile(self.data['types'], self.meta['stages']+1))
        assert np.all(self.left//self.ntail == self.right//self.ntail)
        assert np.all(self.successor[self.left] != self.left)
        assert np.all(self.successor[self.right] != self.right)
        assert np.all(self.data['delay_cap'] >= 0)
        assert np.all(self.original[self.left] != self.original[self.right])
        assert np.all(self.left < self.right)
        assert np.all(self.data['delay_weight'] >= 0) and np.all(self.data['spill_cost'] >= 0)
        assert np.all(self.data['depart'] >= 0) and np.all(self.data['distance'] >= 0)
        assert np.all(self.low_validity())
        self.pair_stage = self.left//self.ntail
        self.left_tail = self.left % self.ntail
        self.right_tail = self.right % self.ntail
        assert np.all(self.left_tail//self.width == self.right_tail//self.width)
        self.pair_cost = self.data['swap_cost'].sum(axis=1)
        self.arrival_const = (self.data['depart']-self.data['scheduled'])[:,None]+self.data['noncruise']
        self.distance = self.data['distance'][:,None]
        self.coeff = self.data['coeff'].transpose(2,0,1)
        self.low = self.data['original_speed']
        self.high = self.data['upper_speed']
        self.rate = self.data['delay_weight'][:,None]
        assert np.all(self.coeff[[0,2,3]] >= 0)
        self.nonzero = np.flatnonzero(self.distance[:,0] != 0)
        self.scale = self.meta['fuel_price'] + self.meta['carbon_price']*self.meta['carbon_factor']
        self.baseline = self.fuel(self.low)[self.rows,self.original].sum()
        self.limit = self.baseline*(1+self.meta['allowed_increment_fraction'])
        self.involved = np.bincount(np.r_[self.left,self.right],minlength=self.nflights)>0
        allowed_duration = self.data['delay_cap']-self.arrival_const[self.rows,self.original]
        assert np.all(allowed_duration[self.involved]>0)
        self.floor = np.divide(self.distance[:,0], allowed_duration, out=np.zeros(self.nflights), where=self.involved)
        ceiling = self.high[self.rows,self.original]
        assert np.all(self.floor <= ceiling)
        self.floor = np.minimum(ceiling, np.maximum(self.low[self.rows,self.original],
                                                    np.nextafter(self.floor, np.inf)))
        end = self.data['depart'][:,None]+self.data['turnaround'][:,None]+self.data['noncruise']+self.distance/self.low
        assert np.max(end-self.data['depart'][self.successor,None]) < 1e-8
        end_orig = end[self.rows,self.original]
        assert np.all(end_orig[self.left] <= self.data['depart'][self.successor[self.right]])
        assert np.all(end_orig[self.right] <= self.data['depart'][self.successor[self.left]])
        assert np.all((self.data['scheduled']+self.data['delay_cap']+self.data['turnaround'])>=0)
        valid = np.ones(self.left.size, dtype=bool)
        for shift in range(1,self.meta['stages']+1):
            longer = self.left+shift*self.ntail < self.nflights
            ids = np.flatnonzero(longer)
            valid[ids] &= ((self.data['seats'][self.original[self.right[ids]]] <= self.data['passengers'][self.left[ids]+shift*self.ntail]) &
                           (self.data['seats'][self.original[self.left[ids]]] <= self.data['passengers'][self.right[ids]+shift*self.ntail]))
        group_id = self.left_tail//self.width
        self.groups = [np.flatnonzero((group_id==group)&valid) for group in range(self.meta['groups'])]
        endpoints = np.concatenate((self.left, self.right))
        partners = np.concatenate((self.right, self.left))
        order = np.argsort(endpoints, kind='stable')
        self.neighbors = np.split(partners[order], np.cumsum(np.bincount(endpoints, minlength=self.nflights))[:-1])

    def low_validity(self):
        return (self.data['original_speed'] > 0) & (self.data['upper_speed'] >= self.data['original_speed'])

    def fuel(self, speed):
        first, second, third, fourth = self.coeff
        return self.distance*(first*speed**2+second*speed+third/speed**2+fourth/speed**3)

    def speed_table(self, price):
        """Minimize each convex fuel-plus-delay cost on its speed interval."""
        active = self.nonzero
        lower, upper = self.low[active], self.high[active]
        first, second, third, fourth = self.coeff[:,active,:]
        arrival_const, distance, rate = self.arrival_const[active], self.distance[active], self.rate[active]
        for _ in range(SPEED_STEPS):
            speed = (lower+upper)*0.5
            inv = 1.0/speed
            inverse_squared = inv*inv
            derivative = price*(2*first*speed+second-(2*third+3*fourth*inv)*inverse_squared*inv)
            derivative -= np.where(arrival_const+distance*inv>0,rate*inverse_squared,0.)
            faster = derivative < 0
            lower = np.where(faster,speed,lower)
            upper = np.where(faster,upper,speed)
        speed = self.low.copy()
        speed[active] = (lower+upper)*0.5
        return speed

    def speed_error_bound(self, price):
        """Bound the speed bisection's objective overestimate using a Lipschitz bound."""
        first, second, third, fourth = self.coeff
        inverse = 1.0/self.low
        slope = self.distance*(price*(2*first*self.high+np.abs(second) +
                                      (2*third+3*fourth*inverse)*inverse**3)+self.rate*inverse**2)
        roundoff = 4*np.spacing(self.high)
        interval = (self.high-self.low)*2.0**-SPEED_STEPS
        return np.max(slope*(interval+roundoff),axis=1).sum()

    def values(self, speed, price):
        return self.rate*np.maximum(self.arrival_const+self.distance/speed,0)+price*self.fuel(speed)

    def edge_values(self, speed, price):
        free = self.values(speed,price)
        bounded = speed.copy()
        bounded[self.rows,self.original] = np.maximum(speed[self.rows,self.original],self.floor)
        base = self.values(bounded,price)[self.rows,self.original]
        vector = free-base[:,None]
        forward = vector.copy()
        for stage in reversed(range(self.meta['stages'])):
            forward[stage*self.ntail:(stage+1)*self.ntail] += forward[(stage+1)*self.ntail:(stage+2)*self.ntail]
        delta = (self.pair_cost + forward[self.successor[self.left], self.original[self.right]] +
                 forward[self.successor[self.right], self.original[self.left]])
        return delta, np.maximum(0,base-free[self.rows,self.original]), base.sum()-price*self.baseline

    def decisions(self, selected, speed):
        assigned = self.original.copy()
        left, right = self.left[selected], self.right[selected]
        for shift in range(1,self.meta['stages']+1):
            mask = left+shift*self.ntail < self.nflights
            assigned[left[mask]+shift*self.ntail] = self.original[right[mask]]
            assigned[right[mask]+shift*self.ntail] = self.original[left[mask]]
        required = assigned[self.successor]!=self.original
        for endpoint, partner in ((self.left,self.right),(self.right,self.left)):
            np.logical_or.at(required,endpoint,assigned[self.successor[partner]]!=self.original[endpoint])
        required &= assigned==self.original
        assert np.all(~required | self.involved)
        chosen = speed[self.rows,assigned].copy()
        chosen[required] = np.maximum(chosen[required],self.floor[required])
        return assigned, chosen

    def verify(self, selected, assigned, speed):
        assert np.all(self.data['seats'][assigned]<=self.data['passengers'])
        assert np.array_equal(assigned[:self.ntail],self.data['types'])
        assert np.issubdtype(selected.dtype, np.integer)
        assert np.all((selected>=0)&(selected<self.left.size))
        assert np.unique(np.r_[self.left_tail[selected],self.right_tail[selected]]).size==2*selected.size
        active_swap = np.zeros(self.nflights,dtype=bool)
        active_swap[self.left[selected]] = active_swap[self.right[selected]] = True
        assert np.all((assigned==assigned[self.successor]) | active_swap)
        assert np.array_equal(assigned[self.successor[self.left[selected]]],self.original[self.right[selected]])
        assert np.array_equal(assigned[self.successor[self.right[selected]]],self.original[self.left[selected]])
        assert np.all(np.isfinite(speed))
        assert np.all(speed>=self.low[self.rows,assigned]) and np.all(speed<=self.high[self.rows,assigned])
        duration = self.distance[:,0]/speed
        end = self.data['depart']+self.data['turnaround']+self.data['noncruise'][self.rows,assigned]+duration
        other = assigned!=self.original
        assert np.all(assigned[other]==assigned[self.successor[other]])
        assert np.all(end[other]<=self.data['depart'][self.successor[other]]+1e-8)
        allowance = self.data['scheduled']+self.data['delay_cap']+self.data['turnaround']
        end = np.where(other,0,end)
        for endpoint, partner in ((self.rows,self.rows),(self.left,self.right),(self.right,self.left)):
            next_flight = self.successor[partner]
            lhs = np.where(assigned[next_flight]==self.original[endpoint],self.data['depart'][next_flight],allowance[endpoint])
            assert np.max(end[endpoint]-lhs)<=1e-8
        first,second,third,fourth = self.coeff[:,self.rows,assigned]
        fuel = np.sum(self.distance[:,0]*(first*speed**2+second*speed+third/speed**2+fourth/speed**3))
        delays = np.maximum(self.arrival_const[self.rows,assigned]+duration,0)
        cost = delays@self.rate[:,0]+self.scale*(fuel-self.baseline)+self.pair_cost[selected].sum()
        return float(cost), float(fuel)

    def export(self, output, selected, speed_table):
        assigned, speed = self.decisions(selected,speed_table)
        objective, fuel = self.verify(selected,assigned,speed)
        if fuel > self.limit:
            return objective, fuel, False
        velocity = np.zeros_like(speed_table)
        velocity[self.rows,assigned] = speed
        archive = io.BytesIO()
        np.savez_compressed(archive, assigned=assigned.astype(np.int64), swaps=np.sort(selected.astype(np.int64)),
                            velocity=velocity, dep_delay=np.zeros_like(velocity), integer_error=np.zeros(1))
        with open(output+'.tmp','w') as target:
            json.dump({'objective':objective,'npz_base64':base64.b64encode(archive.getvalue()).decode('ascii')},target,separators=(',',':'))
        os.replace(output+'.tmp',output)
        print(f'objective={objective:.10f} pairs={selected.size} fuel/baseline={fuel/self.baseline:.8f}',flush=True)
        return objective,fuel,True

    def solve_group(self, group, delta, bonus, time_limit):
        """Weighted general matching with a bonus for every avoidable speed floor."""
        group_deadline = time.monotonic() + time_limit
        edge_ids = self.groups[group]
        local_left = self.left_tail[edge_ids] % self.width
        local_right = self.right_tail[edge_ids] % self.width
        stages = self.pair_stage[edge_ids]
        start = group*self.width
        types = self.original[start:start+self.width]
        max_stage = int(stages.max()) if stages.size else -1
        candidates = []
        costs = delta[edge_ids]
        for stage in range(max_stage+1):
            flights = start+stage*self.ntail+np.arange(self.width)
            for flight in flights[bonus[flights]>0]:
                local = (flight-start)%self.ntail
                current = stages<=stage
                own_edges = np.flatnonzero(current&((local_left==local)|(local_right==local)))
                neighbor_local = self.neighbors[flight]%self.ntail-start
                for_type = types[local]
                if neighbor_local.size >= np.count_nonzero(types==for_type):
                    continue
                marked = np.zeros(self.width,dtype=bool)
                marked[neighbor_local] = True
                l_good = np.flatnonzero(current & marked[local_left] &
                                        (types[local_right]==for_type) & (local_right!=local))
                r_good = np.flatnonzero(current & marked[local_right] &
                                        (types[local_left]==for_type) & (local_left!=local))
                recipients = np.r_[local_left[l_good],local_right[r_good]]
                if np.any(np.bincount(recipients,minlength=self.width)[neighbor_local]==0):
                    continue
                donors = np.r_[local_right[l_good],local_left[r_good]]
                if np.unique(donors).size < neighbor_local.size:
                    continue
                cover = np.r_[l_good,r_good]
                order = np.argsort(recipients)
                counts = np.bincount(recipients[order],minlength=self.width)
                supports = [ids for ids in np.split(cover[order],np.cumsum(counts)[:-1]) if ids.size]
                candidates.append((bonus[flight],own_edges,supports))

        def reduce_edges(candidates):
            """Delete an edge only when dropping it saves more than all bonuses it can destroy."""
            keep = np.ones(edge_ids.size,dtype=bool)
            while True:
                allowance = np.zeros(edge_ids.size)
                for gain, _, supports in candidates:
                    for support in supports:
                        allowance[support] += gain
                new_keep = keep & (costs<=allowance+1e-10)
                if np.array_equal(new_keep,keep):
                    return new_keep,candidates
                keep = new_keep
                viable = []
                for gain, incident, supports in candidates:
                    supports = [support[keep[support]] for support in supports]
                    if all(support.size for support in supports):
                        viable.append((gain,incident[keep[incident]],supports))
                candidates = viable

        keep, candidates = reduce_edges(candidates)
        if not np.any(keep):
            return np.empty(0,dtype=np.int64),0.0,True
        renumber = np.full(edge_ids.size,-1,dtype=int)
        renumber[keep] = np.arange(np.count_nonzero(keep))
        edge_ids = edge_ids[keep]
        local_left, local_right = local_left[keep],local_right[keep]
        count = edge_ids.size
        cols = [np.tile(np.arange(count),2)]
        rows = [np.r_[local_left, local_right]]
        values = [np.ones(2*count)]
        up = [1.0]*self.width
        bonuses = []
        for gain, incident, supports in candidates:
            var = count+len(bonuses)
            bonuses.append(-gain)
            if incident.size:
                cols.append(np.r_[renumber[incident],var]); rows.append(np.full(incident.size+1,len(up))); values.append(np.ones(incident.size+1)); up.append(1.)
            for support in supports:
                cols.append(np.r_[renumber[support],var]); rows.append(np.full(support.size+1,len(up))); values.append(np.r_[-np.ones(support.size),1.]); up.append(0.)
        cost = np.r_[delta[edge_ids],bonuses]
        matrix = coo_matrix((np.concatenate(values),(np.concatenate(rows),np.concatenate(cols))),shape=(len(up),len(cost))).tocsc()
        integer = np.r_[np.ones(count,dtype=np.uint8),np.zeros(len(bonuses),dtype=np.uint8)]
        options = {'time_limit':max(0.01,group_deadline-time.monotonic()),'mip_rel_gap':1e-11,
                   'mip_abs_gap':1e-8,'threads':2}
        with warnings.catch_warnings():
            warnings.filterwarnings('ignore',message='Unrecognized options detected')
            result = milp(cost, integrality=integer, bounds=Bounds(0.,1.), constraints=LinearConstraint(matrix,-np.inf,up),options=options)
        if result.x is None:
            picked = []
            used = np.zeros(self.width,dtype=bool)
            for elem in np.argsort(cost[:count]):
                if cost[elem]>=0:
                    break
                if not (used[local_left[elem]] or used[local_right[elem]]):
                    picked.append(edge_ids[elem])
                    used[[local_left[elem],local_right[elem]]] = True
            return np.array(picked,dtype=np.int64),-np.inf,False
        dual = getattr(result,'mip_dual_bound',None)
        return edge_ids[result.x[:count]>0.5],float(dual) if dual is not None else -np.inf,result.status==0


def main(instance, output):
    start = time.monotonic()
    seconds = int(os.environ.get('ORTOPIA_SECONDS_LEFT','3600'))
    deadline = start+seconds-max(2,min(30,seconds*0.05))
    problem = Recovery(instance)
    speed = problem.speed_table(problem.scale)
    empty = np.empty(0,dtype=np.int64)
    best_obj,_,exported = problem.export(output,empty,speed)
    if not exported:
        best_obj,_,exported = problem.export(output,empty,problem.speed_table(problem.scale*1000))
        assert exported

    def checkpoint(selected_groups, candidate_speed):
        nonlocal best_obj
        if not selected_groups:
            return
        selected = np.concatenate(selected_groups)
        assigned, chosen = problem.decisions(selected,candidate_speed)
        objective, fuel = problem.verify(selected,assigned,chosen)
        if fuel<=problem.limit and objective<best_obj:
            best_obj,_,_ = problem.export(output,selected,candidate_speed)

    count = len(problem.groups)
    best_bound = -np.inf
    for attempt in range(12):
        if time.monotonic()>=deadline:
            break
        price = problem.scale*(1.1**attempt)
        if attempt:
            speed = problem.speed_table(price)
        delta,bonus,base = problem.edge_values(speed,price)
        selected_groups = []
        lower_bounds = []
        n_done = 0
        for group in range(count):
            remaining = deadline-time.monotonic()
            if remaining<=0.2:
                break
            group_time = min(3.0+3.0*attempt, max(0.025, remaining/(count-group)))
            selected, lower, done = problem.solve_group(group,delta,bonus,group_time)
            selected_groups.append(selected)
            lower_bounds.append(lower)
            n_done += done
            if (group+1)%16==0:
                checkpoint(selected_groups,speed)
        checkpoint(selected_groups,speed)
        if len(selected_groups) < count:
            break
        multiplier = price-problem.scale
        bound = (base + sum(lower_bounds) - multiplier*(problem.limit-problem.baseline)
                 - problem.speed_error_bound(price) - 1e-5)
        best_bound = max(best_bound,bound)
        print(f'price={price:.8f} groups={count} solved={n_done} lower={best_bound:.8f} '
              f'gap={best_obj-best_bound:.8f} elapsed={time.monotonic()-start:.2f}',flush=True)
        if best_obj-best_bound<=2e-5:
            break


if __name__=='__main__':
    main(sys.argv[1],sys.argv[2])

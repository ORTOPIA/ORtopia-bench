#!/usr/bin/env python3
"""Search finite-state controllers and certify them in the moving public model."""
import os
import sys
import time

START = time.monotonic()
SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT'])
for variable in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS',
                 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[variable] = '1'

import base64
import json
from pathlib import Path
import zipfile
import numpy as np
from scipy.linalg import inv, solve


def report(*args):
    print(f'{time.monotonic()-START:.1f}s', *args, file=sys.stderr, flush=True)


class Instance:
    def __init__(self, instance_path):
        with open(instance_path) as stream:
            specification = json.load(stream)
        with np.load(Path(instance_path).parent / 'data.npz', allow_pickle=False) as arrays:
            self.backlog = arrays['backlog'].astype(np.int64)
            self.congestion = arrays['congestion'].astype(np.int64)
            self.closing = arrays['closing_cost'].astype(np.int64)
            self.coeff = arrays['cost_coefficients'].astype(np.int64)
            self.moves = arrays['public_moves'].astype(np.int64)
            signal_one = arrays['signal_one_numerators']
            signal_den = arrays['signal_denominators']
            trans = arrays['transition_numerators']
        self.levels = int(specification['levels'])
        self.modes = int(specification['public_modes'])
        assert self.levels**2 == self.modes
        self.joint = trans[:, None, :, :] * np.stack((signal_den[:, None]-signal_one,
                                                       signal_one), axis=1)[:, :, None, :]
        self.joint_den = trans.sum(axis=2) * signal_den[:, None]
        self.weight = self.joint / (4.0 * self.joint_den[:, None, :, None])
        self.stage = (self.coeff[:, :, 0, None, None]
                      + self.coeff[:, :, 1, None, None] * self.backlog[None, None, :, None]
                      + self.coeff[:, :, 2, None, None] * self.congestion[None, None, None, :]
                      + self.closing[None, :, None, None] / 2.0) / 1024.0

    def grid(self, grid):
        memory = np.arange(grid+1)[None, None, :]
        joint = self.joint[:, :, 0, :, None] * (grid-memory[:, :, None, :]) \
            + self.joint[:, :, 1, :, None] * memory[:, :, None, :]
        return (2 * grid * joint[:, :, 1] + joint.sum(axis=2)) // (2 * joint.sum(axis=2))


class StaticSearch:
    """Constant-public surrogate with affine policy values and rank-two pivots."""
    def __init__(self, instance, grid, samples):
        self.instance = instance
        self.grid = grid
        self.size = size = grid+1
        nextmem = instance.grid(grid)
        self.memory = nextmem
        self.reward = np.tile(instance.coeff[:, :, None, :].astype(float)/1024,
                              (1, 1, size, 1)).transpose(0, 2, 1, 3).reshape(2, 2*size, 3)
        self.reward[:, :, 0] += np.tile(instance.closing, size)[None, :] / 2048
        self.transition = np.zeros((2, 2*size, 2*size))
        for act in range(2):
            for sig in range(2):
                for dest in range(2):
                    for hidden in range(2):
                        self.transition[act, 2*np.arange(size)+hidden, 2*nextmem[act,sig]+dest] += (
                            2.0 * instance.weight[act,sig,hidden,dest])
        self.indices = np.arange(2*size)
        self.initial = np.array([grid//2, grid//2+1, (3*grid)//2, (3*grid)//2+1])
        self.prior = np.array([.375, .125, .125, .375])
        self.eye = np.eye(2*size)
        coordinates = (np.arange(samples) + .5) * instance.levels / samples - .5
        xx, yy = np.meshgrid(coordinates, coordinates, indexing='ij')
        self.points = np.stack((np.ones_like(xx), xx, yy)).reshape(3, -1)
        self.best = np.full(samples*samples, np.inf)
        self.winner = np.zeros(samples*samples, np.int32)
        self.keys = {}
        self.policies = []
        self.affine = []

    def consider(self, policy, affine):
        key = policy.tobytes()
        if key in self.keys:
            return self.keys[key]
        index = len(self.policies)
        self.keys[key] = index
        self.policies.append(policy.copy())
        self.affine.append(affine.copy())
        scores = affine @ self.points
        mask = scores < self.best - 2e-13
        self.best[mask] = scores[mask]
        self.winner[mask] = index
        return index

    def policy_model(self, policy, inverse=False):
        actions = policy.repeat(2)
        discounted = self.transition[actions,self.indices]
        reward = self.reward[actions,self.indices]
        matrix = self.eye-discounted
        fundamental = inv(matrix, overwrite_a=True, check_finite=False) if inverse else None
        return (fundamental @ reward if inverse else
                solve(matrix,reward,overwrite_a=True,check_finite=False)), fundamental

    def initialize(self):
        memory = np.arange(self.size)
        for pivot in range(self.size+1):
            policy = (memory >= pivot).astype(np.uint8)
            value, _ = self.policy_model(policy)
            self.consider(policy, self.prior @ value[self.initial])

    def retarget(self, samples):
        """Retain the affine envelope and add its exact polygon vertices as probes."""
        coefficients = np.asarray(self.affine)
        incumbents = np.unique(self.winner)
        limit = self.instance.levels - 1
        rectangle = np.array([[0., 0.], [float(limit), 0.],
                              [float(limit), float(limit)], [0., float(limit)]])
        probes = []
        for index in incumbents:
            polygon = rectangle
            for other in incumbents:
                if other == index:
                    continue
                difference = coefficients[other] - coefficients[index]
                sign = polygon @ difference[1:] + difference[0] + 5e-12
                if np.all(sign >= 0):
                    continue
                if np.all(sign < 0):
                    break
                clipped = []
                for vertex in range(len(polygon)):
                    previous = vertex - 1
                    if (sign[vertex] >= 0) != (sign[previous] >= 0):
                        fraction = sign[previous] / (sign[previous] - sign[vertex])
                        clipped.append(polygon[previous] + fraction * (polygon[vertex] - polygon[previous]))
                    if sign[vertex] >= 0:
                        clipped.append(polygon[vertex])
                polygon = np.asarray(clipped)
            else:
                if len(polygon):
                    midpoint = polygon.mean(axis=0)
                    probes.extend(polygon * .9999 + midpoint * .0001)
                    probes.append(midpoint)
        axis = (np.arange(samples) + .5) * self.instance.levels / samples - .5
        coords = np.column_stack((np.repeat(axis, samples), np.tile(axis, samples)))
        if probes:
            coords = np.vstack((coords,probes))
        self.regular_count = samples*samples
        self.points = np.vstack((np.ones(len(coords)),coords.T))
        self.best = np.full(len(coords),np.inf)
        self.winner = np.zeros(len(coords),np.int32)
        for start in range(0,len(coefficients),96):
            scores = coefficients[start:start+96] @ self.points
            indices = np.argmin(scores,axis=0)
            values = np.take_along_axis(scores,indices[None],axis=0)[0]
            better = values < self.best - 2e-13
            self.best[better] = values[better]
            self.winner[better] = indices[better] + start

    def static_score(self):
        return self.best[:getattr(self,'regular_count',len(self.best))].mean()

    def expand(self, index, pairs=False, triple=False):
        policy = self.policies[index]
        value, fundamental = self.policy_model(policy, inverse=True)
        occupancy = self.prior @ fundamental[self.initial]
        actions = policy.repeat(2)
        delta_trans = self.transition[1-actions,self.indices]-self.transition[actions,self.indices]
        delta_reward = (self.reward[1-actions,self.indices]-self.reward[actions,self.indices]
                        + delta_trans @ value)
        interaction = delta_trans @ fundamental
        base = self.prior @ value[self.initial]
        visited = np.flatnonzero(occupancy.reshape(-1,2).sum(axis=1) > 1e-12)
        first = np.arange(self.size)*2
        selected = first[visited,None] + np.arange(2)
        systems = np.eye(2) - interaction[selected[:,:,None], selected[:,None,:]]
        adjustments = np.linalg.solve(systems, delta_reward[selected])
        single = base + np.einsum('bi,bij->bj', occupancy[selected], adjustments)
        for memory, affine in zip(visited, single):
            new = policy.copy()
            new[memory] ^= 1
            self.consider(new, affine)
        if not pairs:
            return
        focus = np.flatnonzero(self.winner == index)
        if not focus.size:
            return
        sample_points = self.points[:,focus]
        base_score = base @ sample_points
        single_loss = (single @ sample_points - base_score).min(axis=1)
        loop = visited[np.argsort(single_loss)[:min(20,len(visited))]]
        direct = self.memory[1-policy[loop],:,loop].ravel()
        proximity = np.unique(np.r_[loop, np.clip(loop-1,0,self.grid),np.clip(loop+1,0,self.grid),direct])
        interesting = set(map(int, loop))
        variants = np.array([(a,b) for a in loop for b in proximity if a != b and
                             (b not in interesting or a < b)], dtype=np.intp)
        if not variants.size:
            return
        if triple:
            from itertools import combinations
            triple_pool = np.unique(np.r_[loop[:12], np.clip(loop[:4]-1,0,self.grid),
                                          np.clip(loop[:4]+1,0,self.grid),
                                          self.memory[1-policy[loop[:5]],:,loop[:5]].ravel()])
            variants = [variants,np.array(list(combinations(triple_pool,3)), dtype=np.intp)]
        else:
            variants = [variants]
        for subset in variants:
            if not subset.size:
                continue
            dim = 2*subset.shape[1]
            selected = (subset[:,:,None]*2 + np.arange(2)).reshape(-1,dim)
            systems = np.eye(dim) - interaction[selected[:,:,None], selected[:,None,:]]
            adjustments = np.linalg.solve(systems, delta_reward[selected])
            affines = base + np.einsum('bi,bij->bj', occupancy[selected], adjustments)
            useful = np.zeros(len(subset),dtype=bool)
            for start in range(0,len(subset),192):
                evaluations = affines[start:start+192] @ sample_points
                useful[start:start+192] = np.any(evaluations < self.best[focus]-2e-13,axis=1)
            for changed, affine in zip(subset[useful],affines[useful]):
                new = policy.copy()
                new[changed] ^= 1
                self.consider(new, affine)

    def improve(self, deadline, rounds, depth=2):
        expanded = set()
        for iteration in range(rounds):
            winners, counts = np.unique(self.winner, return_counts=True)
            pending = [int(i) for i in winners[np.argsort(-counts)] if i not in expanded]
            if not pending:
                break
            for index in pending:
                if time.monotonic() >= deadline:
                    return
                self.expand(index, pairs=(depth>=2), triple=(depth>=3))
                expanded.add(index)

    def full_policy(self):
        """Construct the envelope with a first-order correction for public drift."""
        coeffs = np.asarray(self.affine)
        almost = np.unique(self.winner)
        coords = self.points
        near = []
        for start in range(0,len(coeffs),96):
            gap = (coeffs[start:start+96] @ coords - self.best).min(axis=1)
            near.extend(start + np.flatnonzero(gap < 1.8e-4))
        candidates = np.union1d(almost, np.asarray(near,dtype=np.intp))
        inst = self.instance
        best = np.full((inst.levels,inst.levels),np.inf)
        assignment = np.zeros(best.shape,dtype=np.int32)
        models = []
        full_policies = []
        if self.grid <= 8:
            candidates = np.union1d(candidates, np.arange(self.size+1))
        for candidate in candidates:
            policy = self.policies[candidate]
            value, fundamental = self.policy_model(policy, inverse=True)
            act = policy.repeat(2)
            xx_shift = inst.moves[act,:,0].mean(axis=1)
            yy_shift = inst.moves[act,:,1].mean(axis=1)
            matrix = self.transition[act,self.indices]
            drift = xx_shift * (matrix @ value[:,1]) + yy_shift * (matrix @ value[:,2])
            value[:,0] += fundamental @ drift
            affine = self.prior @ value[self.initial]
            score = (affine[0] + affine[1] * inst.backlog[:,None]
                     + affine[2] * inst.congestion[None,:])
            mask = score < best-2e-13
            if np.any(mask):
                best[mask] = score[mask]
                assignment[mask] = len(models)
                models.append(value.reshape(self.size,2,3))
                full_policies.append(policy)
        planes = np.array(full_policies, dtype=bool).T[:, assignment]
        return planes, assignment, np.array(models)


def screen(inst, deadline, grids=range(4,129,4)):
    searches = []
    for grid in grids:
        if searches and time.monotonic() >= deadline:
            break
        search = StaticSearch(inst,grid,35)
        search.initialize()
        search.improve(deadline,6,depth=2)
        searches.append(search)
        report('static grid',grid,'score',f'{search.best.mean():.10f}',
               'envelope',len(np.unique(search.winner)))
    return searches


class FullModel:
    """Original Markov chain on public state, controller memory, and hidden state."""
    def __init__(self, inst, grid):
        self.inst = inst
        self.grid = grid
        self.size = grid+1
        self.next = inst.grid(grid)
        self.levels = inst.levels
        self.stage_single = inst.stage.astype(np.float32)
        self.stage_scaled = inst.stage * (1024*4096)
        self.shape = (self.size, 2, self.levels, self.levels)
        self.initial = ((grid//4, 0, 3), (grid//4, 1, 1),
                        (3*grid//4, 0, 1), (3*grid//4, 1, 3))
        self.scratch = {}

    def get_scratch(self, dtype, name):
        key = (np.dtype(dtype), name)
        if key not in self.scratch:
            self.scratch[key] = np.empty((self.levels,self.levels), dtype=dtype)
        return self.scratch[key]

    def objective(self, values, unit=1):
        weighted = sum(weight * values[memory,hidden].sum(dtype=np.float64)
                       for memory,hidden,weight in self.initial)
        return weighted / (8 * self.inst.modes * unit)

    def move_sum(self, act, src, dst):
        """Gather the two clipped successor public cells, without multiplying by 1/2."""
        first = True
        for backlog, congestion in self.inst.moves[act]:
            if backlog:
                if backlog == 1:
                    dst_center, src_center = dst[:-1], src[1:]
                    dst_edge, src_edge = dst[-1:], src[-1:]
                else:
                    dst_center, src_center = dst[1:], src[:-1]
                    dst_edge, src_edge = dst[:1], src[:1]
            elif congestion:
                if congestion == 1:
                    dst_center, src_center = dst[:,:-1], src[:,1:]
                    dst_edge, src_edge = dst[:,-1:], src[:,-1:]
                else:
                    dst_center, src_center = dst[:,1:], src[:,:-1]
                    dst_edge, src_edge = dst[:,:1], src[:,:1]
            else:
                dst_center, src_center = dst, src
                dst_edge = src_edge = None
            if first:
                np.copyto(dst_center, src_center)
                if dst_edge is not None:
                    np.copyto(dst_edge, src_edge)
                first = False
            else:
                dst_center += src_center
                if dst_edge is not None:
                    dst_edge += src_edge

    def move_transpose(self, act, src, dst):
        """Scatter to destination public cells from a source mass plane."""
        dst.fill(0)
        for backlog, congestion in self.inst.moves[act]:
            if backlog == 1:
                dst[1:] += src[:-1]
                dst[-1] += src[-1]
            elif backlog == -1:
                dst[:-1] += src[1:]
                dst[0] += src[0]
            elif congestion == 1:
                dst[:,1:] += src[:,:-1]
                dst[:,-1] += src[:,-1]
            elif congestion == -1:
                dst[:,:-1] += src[:,1:]
                dst[:,0] += src[:,0]
            else:
                dst += src

    def rhs(self, values, memory, act, hidden, dst, exact=False):
        signal0,signal1 = self.next[act,:,memory]
        inst = self.inst
        weights = (inst.joint if exact else inst.weight)[act,:,hidden].reshape(4)
        mix = self.get_scratch(dst.dtype, 'mix')
        term = self.get_scratch(dst.dtype, 'term')
        np.multiply(values[signal0,0], weights[0], out=mix, dtype=dst.dtype)
        for source, weight in zip((values[signal0,1], values[signal1,0], values[signal1,1]),
                                  weights[1:]):
            np.multiply(source, weight, out=term, dtype=dst.dtype)
            mix += term
        self.move_sum(act,mix,dst)
        if exact:
            denominator = 4 * inst.joint_den[act,hidden]
            dst += denominator-1
            np.divide(dst,denominator,out=dst)
            np.floor(dst,out=dst)
            dst += self.stage_scaled[act,hidden]
        else:
            np.add(dst,self.stage_single[act,hidden] if dst.dtype == np.float32 else inst.stage[act,hidden],out=dst)

    def warm_start(self, assignment, affine):
        levels = self.levels
        out = np.empty(self.shape, dtype=np.float32)
        for memory in range(self.size):
            for hidden in range(2):
                intercept,backlog,congestion = affine[:,memory,hidden,:].T
                out[memory,hidden] = (intercept[assignment]
                                      + backlog[assignment] * self.inst.backlog[:,None]
                                      + congestion[assignment] * self.inst.congestion[None,:])
        return out

    def action_types(self, policy):
        mixed = policy.any(axis=(1,2)).astype(np.int8) + policy.all(axis=(1,2))
        return mixed

    def sweep(self, policy, kinds, values, new, exact=False):
        dtype = np.float64 if exact else values.dtype
        work = self.get_scratch(dtype, 'rhs')
        alternate = self.get_scratch(dtype, 'alternate') if exact else work
        for memory in range(self.size):
            kind = kinds[memory]
            for hidden in range(2):
                dest = work if exact else new[memory,hidden]
                self.rhs(values,memory,int(kind==2),hidden,dest,exact)
                if kind == 1:
                    self.rhs(values,memory,1,hidden,alternate,exact)
                    np.copyto(dest,alternate,where=policy[memory])
                if exact:
                    new[memory,hidden] = dest

    def evaluate(self, policy, values, steps, deadline, min_steps=2):
        second = np.empty_like(values)
        kinds = self.action_types(policy)
        for iteration in range(steps):
            if iteration >= min_steps and time.monotonic() >= deadline:
                break
            self.sweep(policy,kinds,values,second)
            values,second = second,values
        return values

    def certify(self, policy, estimate, deadline, polish=12):
        """Integer Bellman arithmetic performed exactly in binary64."""
        unit = 1024*4096
        values = np.empty(self.shape, dtype=np.int32)
        for memory in range(self.size):
            values[memory] = np.rint(estimate[memory].astype(np.float64) * unit)
        del estimate
        kinds = self.action_types(policy)
        required = np.empty_like(values)
        self.sweep(policy,kinds,values,required,exact=True)
        residual = max(0,max(int((required[memory]-values[memory]).max())
                             for memory in range(self.size)))
        values += 2*residual
        report('initial certificate correction',2*residual)
        for iteration in range(polish):
            if time.monotonic() >= deadline:
                break
            self.sweep(policy,kinds,values,required,exact=True)
            change = max(int((values[memory]-required[memory]).max())
                         for memory in range(self.size))
            values,required = required,values
            if change <= 1:
                break
        self.sweep(policy,kinds,values,required,exact=True)
        assert all(np.all(values[memory]>=required[memory]) for memory in range(self.size))
        assert values.min() >= 0 and values.max() <= 18*unit
        return values

    def static_occupancy(self, search, assignment, assigned_policy):
        representatives, representative_cells, buckets = np.unique(
            assignment,return_index=True,return_inverse=True)
        footprints = np.empty((len(representatives),self.size,2),dtype=np.float32)
        for i,public in enumerate(representative_cells):
            policy = assigned_policy[:,public//self.levels,public%self.levels].astype(np.intp)
            _, fundamental = search.policy_model(policy,inverse=True)
            footprints[i] = (search.prior @ fundamental[search.initial]).reshape(self.size,2)
        buckets = buckets.reshape(assignment.shape)
        mass = np.empty(self.shape,dtype=np.float32)
        for memory in range(self.size):
            for hidden in range(2):
                mass[memory,hidden] = footprints[buckets,memory,hidden]
        return mass

    def occupancy(self, policy, steps, deadline, mass=None, active=None):
        """Discounted occupancy under the true hidden chain, with uniform public prior."""
        inst = self.inst
        if mass is None:
            mass = np.zeros(self.shape, dtype=np.float32)
            active = np.zeros(self.size, dtype=bool)
            for memory,hidden,weight in self.initial:
                mass[memory,hidden] = weight / 8
                active[memory] = True
        elif active is None:
            active = mass.any(axis=(1,2,3))
        second = np.zeros_like(mass)
        kinds = self.action_types(policy)
        masked = self.get_scratch(np.float32, 'masked')
        shifted = self.get_scratch(np.float32, 'shifted')
        term = self.get_scratch(np.float32, 'term')
        for iteration in range(steps):
            if iteration and time.monotonic() >= deadline:
                break
            second.fill(0)
            newactive = np.zeros_like(active)
            for memory,hidden,weight in self.initial:
                second[memory,hidden] = weight / 8
                newactive[memory] = True
            for memory in np.flatnonzero(active):
                kind = kinds[memory]
                for act in ((0,1) if kind==1 else (kind//2,)):
                    for hidden in range(2):
                        source = mass[memory,hidden]
                        if kind == 1:
                            masked.fill(0)
                            np.copyto(masked,source,where=policy[memory] if act else ~policy[memory])
                            source = masked
                        self.move_transpose(act,source,shifted)
                        for signal,dest_mem in enumerate(self.next[act,:,memory]):
                            newactive[dest_mem] = True
                            for new_hidden in range(2):
                                np.multiply(shifted,np.float32(inst.weight[act,signal,hidden,new_hidden]),out=term)
                                second[dest_mem,new_hidden] += term
            mass,second = second,mass
            active = newactive
        return mass,active

    def improvement(self, policy, values, mass, active, minimum=8e-9):
        result = policy.copy()
        difference = self.get_scratch(np.float32, 'difference')
        one = self.get_scratch(np.float32, 'one')
        zero = self.get_scratch(np.float32, 'zero')
        term = self.get_scratch(np.float32, 'weighted')
        changed = 0
        predicted = 0.
        for memory in np.flatnonzero(active):
            difference.fill(0)
            for hidden in range(2):
                self.rhs(values,memory,1,hidden,one)
                self.rhs(values,memory,0,hidden,zero)
                np.subtract(one,zero,out=term)
                term *= mass[memory,hidden]
                difference += term
            mask = np.where(policy[memory],difference>minimum,difference < -minimum)
            result[memory] ^= mask
            changed += np.count_nonzero(mask)
            predicted -= np.abs(difference[mask]).sum(dtype=np.float64) / self.inst.modes
        return result, changed, predicted


def npy_member(archive, name, array):
    with archive.open(name + '.npy', 'w', force_zip64=True) as handle:
        np.lib.format.write_array(handle, np.asarray(array), allow_pickle=False)


class Base64Archive:
    """A write-only binary ZIP sink which streams encoded bytes into JSON."""
    def __init__(self, stream):
        self.stream = stream
        self.position = 0
        self.tail = b''

    def tell(self):
        return self.position

    def write(self, data):
        count = len(data)
        if count:
            data = self.tail + data
            end = len(data) - len(data) % 3
            if end:
                self.stream.write(base64.b64encode(data[:end]))
            self.tail = data[end:]
            self.position += count
        return count

    def flush(self):
        self.stream.flush()

    def finish(self):
        self.stream.write(base64.b64encode(self.tail))
        self.tail = b''


def export(path, policy, model, objective, certificate=None):
    path = Path(path)
    path.parent.mkdir(exist_ok=True, parents=True)
    temporary = path.with_name(path.name+'.tmp')
    try:
        with temporary.open('wb') as stream:
            stream.write((f'{{"objective":{objective:.15g},"npz_base64":"').encode())
            sink = Base64Archive(stream)
            with zipfile.ZipFile(sink,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=1) as archive:
                npy_member(archive,'g',np.int32(model.grid))
                npy_member(archive,'action',policy.reshape(model.size,-1).T.astype(np.uint8,order='F'))
                if certificate is not None:
                    npy_member(archive,'scale',np.int32(4096))
                    with archive.open('values.npy','w',force_zip64=True) as handle:
                        np.lib.format.write_array_header_1_0(handle, {
                            'descr': np.lib.format.dtype_to_descr(certificate.dtype),
                            'fortran_order': True,
                            'shape': (model.inst.modes,model.size,2),
                        })
                        for hidden in range(2):
                            for memory in range(model.size):
                                handle.write(memoryview(certificate[memory,hidden]).cast('B'))
            sink.finish()
            stream.write(b'"}\n')
        os.replace(temporary,path)
    finally:
        if temporary.exists():
            temporary.unlink()
    report('exported',model.grid,f'{objective:.12f}',f'{sink.tell()/2**20:.1f} MiB archive')


def optimize_full(model, policy, values, mass, deadline, rounds):
    score = model.objective(values)
    random = np.random.default_rng(81091 + model.grid)
    active = None
    for iteration in range(rounds):
        if time.monotonic() + 28 >= deadline:
            break
        mass,active = model.occupancy(policy, 10 if iteration == 0 else 6,
                                      deadline-23,mass=mass,active=active)
        proposal,count,predicted = model.improvement(policy,values,mass,active)
        report('grid',model.grid,'round',iteration,'flips',count,'predicted',f'{predicted:.4g}')
        if count == 0 or predicted >= -8e-10:
            break
        improved = False
        for fraction in (1., .50, .20):
            if time.monotonic() + 12 >= deadline:
                break
            if fraction == 1.:
                new_policy = proposal
            else:
                new_policy = policy.copy()
                for memory in np.flatnonzero(active):
                    changed = policy[memory] != proposal[memory]
                    if changed.any():
                        changed &= random.random(changed.shape,dtype=np.float32) < fraction
                        new_policy[memory] ^= changed
            new_values = model.evaluate(new_policy, values.copy(), 8, deadline-2,min_steps=2)
            new_score = model.objective(new_values)
            report('exact-chain estimate',f'{new_score:.12f}')
            if new_score < score - 1e-9:
                policy,values,score = new_policy,new_values,new_score
                del new_values
                improved = True
                break
            del new_values
        if not improved:
            break
    return policy,values


def main(instance_path, output_path):
    inst = Instance(instance_path)
    deadline = START + SECONDS
    short_search = StaticSearch(inst,4,35)
    short_search.initialize()
    short_search.improve(deadline,4)
    policy,assignment,affine = short_search.full_policy()
    baseline = FullModel(inst,4)
    values = baseline.warm_start(assignment,affine).astype(np.float64)
    if SECONDS >= 12:
        values = baseline.evaluate(policy,values,26,min(deadline-3,START+12))
    baseline_score = baseline.objective(values)
    export(output_path,policy,baseline,baseline_score)
    del policy,assignment,affine,values
    if time.monotonic()+50 >= deadline:
        return

    searches = screen(inst,min(deadline-49,START+35))
    searches.sort(key=lambda item: item.static_score())
    available = deadline - time.monotonic()
    if available < 105:
        preferred = [min(searches,key=lambda item: item.static_score() + 1e-6*item.grid)]
    else:
        preferred = searches[:(5 if available < 400 else 14)]
        for search in preferred:
            if time.monotonic()+95 >= deadline:
                break
            search.retarget(73 if available < 400 else 113)
            search.improve(min(deadline-90,time.monotonic()+5),8,depth=3)
            search.retarget(113 if available < 400 else 153)
            if available >= 400:
                search.improve(min(deadline-90,time.monotonic()+5),6,depth=3)
            report('deep grid',search.grid,'score',f'{search.static_score():.10f}',
                   'envelope',len(np.unique(search.winner)))
        preferred.sort(key=lambda item: item.static_score())

    reserve = 65 if preferred[0].grid > 60 else 30
    champion = None
    runner = None
    shortlist = 2 if available < 230 else min(len(preferred), max(3, int((available-150)/95)))
    for index, search in enumerate(preferred):
        if index >= shortlist or (index and time.monotonic()+reserve+80 >= deadline):
            break
        candidate_start = time.monotonic()
        model = FullModel(inst,search.grid)
        policy,assignment,affine = search.full_policy()
        values = model.warm_start(assignment,affine)
        del affine
        values = model.evaluate(policy,values,9,min(deadline-max(18,reserve-10),time.monotonic()+33),min_steps=1)
        score = model.objective(values)
        report('full grid',model.grid,f'{score:.12f}')
        optimize_time = 105 if available >= 600 else 62
        refine_deadline = min(deadline-reserve, candidate_start+optimize_time)
        if time.monotonic()+42 < refine_deadline:
            mass = model.static_occupancy(search,assignment,policy)
            policy,values = optimize_full(model,policy,values,mass,refine_deadline,4)
            del mass
            score = model.objective(values)
        del assignment
        candidate = (score,model,policy,values)
        if champion is None or score < champion[0]:
            runner = champion
            champion = candidate
        elif runner is None or score < runner[0]:
            runner = candidate
        del model,policy,values,candidate
    if champion is None:
        return
    score,model,policy,values = champion
    if model.grid == 4:
        if score < baseline_score:
            export(output_path,policy,model,score)
        return

    try:
        reserve = max(reserve, 30+model.grid*.34)
        if time.monotonic()+reserve+55 < deadline:
            policy,values = optimize_full(model,policy,values,None,deadline-reserve,10)
            score = model.objective(values)
        if runner is not None and runner[0] < score+0.000012 and time.monotonic()+reserve+85 < deadline:
            old_score,other,other_policy,other_values = runner
            other_policy,other_values = optimize_full(other,other_policy,other_values,None,
                                                     min(deadline-reserve,time.monotonic()+90),3)
            if other.objective(other_values) < score:
                model,policy,values = other,other_policy,other_values
            del other_policy,other_values
        del champion,runner
        export_reserve = 13 + model.grid*.24
        polish = 12 if time.monotonic()+reserve+20 < deadline else 6
        certificate = model.certify(policy,values,deadline-export_reserve,polish=polish)
        upper_bound = model.objective(certificate,1024*4096)
        if upper_bound < baseline_score:
            export(output_path,policy,model,upper_bound,certificate)
    except (MemoryError, OSError) as error:
        report('retaining grid-4 incumbent:',error)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])

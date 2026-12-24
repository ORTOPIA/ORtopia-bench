import os, sys, time, json
start = time.monotonic()
budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
for name in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[name] = '1'
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix, vstack
from scipy.optimize._highspy._core import _Highs
import gurobipy as gp


def elapsed():
    return time.monotonic()-start


def log(*args):
    print(round(elapsed(),2), *args, flush=True)


def limit(info):
    capacity = info['capacity']
    weights = info['probability_weights']
    outcomes = list(zip(info['demand_support'], weights))
    previous = [Fraction(1)]*(capacity+1)
    for size in range(1,info['customers']+1):
        previous = [sum(weight*max(min(Fraction(ship,demand),previous[left-ship])
                    for ship in range(min(left,demand)+1)) for demand,weight in outcomes)/sum(weights)
                    for left in range(capacity+1)]
        if previous[-1] < Fraction(info['target_fill']):
            return size-1
    return size


instance = Path(sys.argv[1])
info = json.loads(instance.read_text())
assert limit(info)==4
count = info['customers']
with np.load(instance.parent/info['data_file'],allow_pickle=False) as data:
    cost = data['cost']
    coords = np.stack((data['x'],data['y']),axis=1)
customers = np.arange(1,count+1,dtype=np.int32)
best = np.inf
incumbent = set()
solution = None


def values(routes):
    return cost[0,routes[:,0]]+cost[routes[:,-1],0]+cost[routes[:,:-1],routes[:,1:]].sum(1)


def save(routes):
    global best, incumbent, solution
    total = int(values(routes).sum())
    if total >= best:
        return
    assert np.array_equal(np.sort(routes[routes>0]),customers)
    tour = np.pad(routes,((0,0),(1,0))).ravel()
    after = np.roll(tour,-1)
    keep = (tour!=0)|(after!=0)
    assert int(cost[tour[keep],after[keep]].sum())==total
    result = {'decisions':{name:{'dtype':'int32','data':arr[keep].tolist()} for name,arr in [('tail',tour),('head',after)]},'objective':total}
    Path(sys.argv[2]+'.tmp').write_text(json.dumps(result))
    os.replace(sys.argv[2]+'.tmp',sys.argv[2])
    solution = routes.copy()
    best = total
    incumbent = set(keys(routes).tolist())
    log('incumbent',best,len(routes))


def keys(routes):
    return np.sort(routes,axis=1).astype(np.int64) @ np.array([1,2048,2048**2,2048**3],np.int64)


def seed():
    near = cost.copy()
    np.fill_diagonal(near,10**7)
    near[:,0]=10**7
    neighbors = np.argsort(near,axis=1)[:,:8].astype(np.int32)
    radial = (cost[0]+cost[:,0])/4
    current = customers[:,None]
    pool = [np.pad(current,((0,0),(0,3)))]
    for depth in range(1,4):
        options = neighbors[current[:,-1]]
        rows,cols = np.where((current[:,:,None]!=options[:,None,:]).all(1))
        current = np.column_stack((current[rows],options[rows,cols]))
        routes = np.pad(current,((0,0),(0,3-depth)))
        score = values(routes)-radial[routes].sum(1)
        order = np.argsort(score)
        _,pos = np.unique(keys(routes[order]),return_index=True)
        order = order[np.sort(pos)]
        take = []
        for idx in range(depth+1):
            ranked = routes[order,idx]
            perm = np.argsort(ranked,kind='stable')
            take.append(order[perm[np.r_[np.ones(3,bool),ranked[perm[3:]]!=ranked[perm[:-3]]]]])
        pool.append(routes[np.unique(np.concatenate(take))])
    return np.vstack(pool)


def incidence(routes):
    rows,cols = np.nonzero(routes)
    return csr_matrix((np.ones(len(rows)),(routes[rows,cols]-1,rows)),shape=(count,len(routes)))


def pricing(dual,threshold,exact):
    middle = cost.astype(float)-dual[:,None]-dual[None,:]
    np.fill_diagonal(middle,np.inf)
    middle[0,:]=middle[:,0]=np.inf
    left = cost.T+cost[0]-dual
    right = cost+cost[:,0]-dual
    for side in [left,right]:
        np.fill_diagonal(side,np.inf)
    left[:,0]=cost[0]
    right[:,0]=cost[:,0]
    width = count+1 if exact else 5
    def sortside(side):
        if exact:
            order = np.argsort(side,axis=1)
        else:
            order = np.argpartition(side,width,axis=1)[:,:width]
            order = np.take_along_axis(order,np.argsort(np.take_along_axis(side,order,1),axis=1),1)
        return order.astype(np.int32),np.take_along_axis(side,order,1)
    starts,first = sortside(left)
    ends,last = sortside(right)
    src,dst = np.where(middle+first[:,0,None]+last[None,:,0]<threshold)
    pieces = []
    for rank in range(width):
        active = middle[src,dst]+first[src,rank]+last[dst,0]<threshold
        src,dst=src[active],dst[active]
        if not len(src): break
        begin = starts[src,rank]
        valid = begin!=dst
        row,col,begin = src[valid],dst[valid],begin[valid]
        subtotal = middle[row,col]+first[row,rank]
        for endrank in range(width):
            valid = subtotal+last[col,endrank]<threshold
            if not valid.any(): break
            row,col,begin,subtotal = row[valid],col[valid],begin[valid],subtotal[valid]
            end = ends[col,endrank]
            ok = (end!=row)&((begin==0)|(end!=begin))
            if ok.any(): pieces.append(np.array([begin[ok],row[ok],col[ok],end[ok]],np.int32).T)
    if not pieces: return np.empty((0,4),np.int32)
    return np.vstack(pieces)


class Master:
    def __init__(self):
        self.lp = _Highs()
        for key,value in [('output_flag',False),('threads',2),('solver','simplex'),('presolve','off')]:
            self.lp.setOptionValue(key,value)
        self.lp.addRows(count,np.ones(count),np.ones(count),0,[0],[],[])
        self.routes = np.empty((0,4),np.int32)
        self.pool = {}
        self.cuts = []
        self.add(seed())

    def cutmatrix(self,routes,cuts):
        if not cuts: return csr_matrix((0,len(routes)))
        idx = incidence(routes)
        rows = np.repeat(np.arange(len(cuts)),list(map(len,cuts)))
        cols = np.concatenate(cuts)-1
        mat = csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(cuts),count))@idx
        mat.data //= 2
        mat.eliminate_zeros()
        return mat.tocsr()

    def add(self,routes):
        if not len(routes): return 0
        costs = values(routes)
        codes = keys(routes)
        order = np.argsort(costs)
        _,pos = np.unique(codes[order],return_index=True)
        order = order[pos]
        keep = [idx for idx in order.tolist() if self.pool.get(int(codes[idx]),np.inf)>costs[idx]]
        if not keep: return 0
        routes,costs = routes[keep],costs[keep]
        self.pool.update(zip(codes[keep].tolist(),costs.tolist()))
        matrix = incidence(routes)
        if self.cuts: matrix = vstack([matrix,self.cutmatrix(routes,self.cuts)])
        matrix = matrix.tocsc()
        size = len(routes)
        self.lp.addCols(size,costs,np.zeros(size),np.full(size,np.inf),matrix.nnz,matrix.indptr,matrix.indices,matrix.data)
        self.routes = np.vstack((self.routes,routes))
        return size

    def solve(self):
        self.lp.run()
        sol = self.lp.getSolution()
        self.frac = np.array(sol.col_value)
        self.reduced = np.array(sol.col_dual)
        self.dual = np.r_[0.,sol.row_dual[:count]]
        self.penalty = -np.array(sol.row_dual[count:])
        self.bound = self.lp.getObjectiveValue()
        log('LP',round(self.bound,3),'columns',len(self.routes),'cuts',len(self.cuts),'fractional',np.sum((self.frac>1e-6)&(self.frac<.999999)))

    def price(self,threshold=-1e-5,exact=True):
        routes = pricing(self.dual,threshold,exact)
        if not len(routes): return 0
        reduced = values(routes)-self.dual[routes].sum(1)
        if self.cuts: reduced += self.cutmatrix(routes,self.cuts).T@self.penalty
        order = np.flatnonzero(reduced<threshold)
        if threshold<0 and len(order)>4000:
            order = order[np.argsort(reduced[order])[:4000]]
        return self.add(routes[order])

    def separate(self):
        support = (self.frac>1e-6)&(self.frac<.999999)
        routes = self.routes[support]
        amount = self.frac[support]
        links = [set() for _ in range(count+1)]
        for idx,route in enumerate(routes.tolist()):
            for node in route:
                if node: links[node].add(idx)
        candidates = set()
        for node,group in enumerate(links):
            if not group: continue
            adj = set(routes[list(group)].ravel().tolist())-{node,0}
            for pair in combinations(adj,2):
                if links[pair[0]] & links[pair[1]]:
                    candidates.add(tuple(sorted((node,*pair))))
        if not candidates: return 0
        candidates = list(candidates)
        violation = self.cutmatrix(routes,candidates)@amount-1
        new = [candidates[idx] for idx in np.argsort(-violation)[:100] if violation[idx]>1e-5]
        if not new: return 0
        mat = self.cutmatrix(self.routes,new)
        self.lp.addRows(len(new),np.full(len(new),-np.inf),np.ones(len(new)),mat.nnz,mat.indptr,mat.indices,mat.data)
        self.cuts.extend(new)
        return len(new)

    def improve(self):
        rng = np.random.default_rng(43)
        points = coords.astype(float)
        points[0]=np.nan
        allroutes = self.routes
        codes = keys(allroutes)
        order = np.argsort(values(allroutes))
        _,pos = np.unique(codes[order],return_index=True)
        select = order[pos]
        allroutes = allroutes[select]
        reduced = self.reduced[select]
        fraction = self.frac[select]
        fixed_keys = keys(allroutes[fraction>.999999])
        for step in range(2500):
            if elapsed()>budget-20 or best<self.bound+.99999: break
            centers = np.nanmean(points[solution],axis=1)
            excess = values(solution)-self.dual[solution].sum(1)
            excess += self.cutmatrix(solution,self.cuts).T@self.penalty
            if step%3:
                center = rng.choice(len(solution),p=(excess.clip(0)+2)/(excess.clip(0)+2).sum())
            else: center = rng.integers(len(solution))
            distances = centers-centers[center]
            transform = np.eye(2)+rng.normal(size=(2,2))*.25
            metric = np.linalg.norm(distances@transform,axis=1)
            if step<12: size = 30
            elif step<40: size = rng.integers(35,65)
            else: size = rng.integers(55,145)
            chosen = np.argsort(metric)[:size]
            global_search = step in (0,12,40) or step%14==7
            if global_search:
                chosen = np.arange(len(solution))
                if step and step%3:
                    stable = np.isin(keys(solution),fixed_keys)
                    chosen = chosen[~stable | (rng.random(len(solution))<.18)]
            elif step>40 and step%4==0:
                metric[np.isin(keys(solution),fixed_keys)] *= 3.5
                chosen = np.argsort(metric)[:size]
            size = len(chosen)
            if not size: continue
            outside = np.delete(solution,chosen,axis=0)
            inside = solution[chosen]
            nodes = np.unique(inside[inside>0])
            allowed = np.zeros(count+1,bool)
            allowed[nodes]=True
            allowed[0]=True
            eligible = np.flatnonzero(allowed[allroutes].all(1))
            local = allroutes[eligible]
            warm = np.isin(keys(local),keys(inside))
            score = reduced[eligible]-fraction[eligible]*500
            if step>40: score *= rng.uniform(.6,1.4,len(score))
            if global_search:
                score[fraction[eligible]>1e-7] -= 10000
            score[warm] = -1e8
            if step<40:
                score[np.sum(local>0,axis=1)<4] -= 100
            ranked = np.argsort(score)[:2000-size]
            candidates = local[ranked]
            matching = warm[ranked]
            if matching.any():
                lookup = dict(zip(keys(inside).tolist(),range(size)))
                for index,code in zip(np.flatnonzero(matching),keys(candidates[matching]).tolist()):
                    position = lookup[code]
                    if values(candidates[index:index+1])[0] < values(inside[position:position+1])[0]:
                        inside[position] = candidates[index]
            routes = np.vstack((inside,candidates[~matching]))
            with gp.Model() as model:
                model.Params.OutputFlag=0
                model.Params.Threads=2
                model.Params.MIPGap=0
                seconds = (18 if step==0 else 35) if global_search else (1.5 if step<40 else 5)
                model.Params.TimeLimit=max(.05,min(seconds,budget-elapsed()-10))
                model.Params.Seed=step
                if global_search: model.Params.MIPFocus=1
                var = model.addMVar(len(routes),vtype='B',obj=values(routes))
                model.addMConstr(incidence(routes)[nodes-1],var,'=',np.ones(len(nodes)))
                if self.cuts and global_search:
                    cuts = self.cutmatrix(routes,self.cuts)
                    active = np.flatnonzero(np.diff(cuts.indptr)>2)[:900]
                    if len(active): model.addMConstr(cuts[active],var,'<',np.ones(len(active)))
                var.Start = (np.arange(len(routes))<size).astype(float)
                model.optimize()
                if model.SolCount: save(np.vstack((outside,routes[var.X>.5])))
            if step%20==0: log('step',step,'gap',best-self.bound)


def main():
    distance = cost.astype(float)
    distance[:,0]=np.inf
    remaining = set(customers.tolist())
    groups = []
    while remaining:
        first = max(remaining,key=lambda node:cost[0,node]+cost[node,0])
        route = [first]
        remaining.remove(first)
        distance[:,first]=np.inf
        while len(route)<4 and remaining:
            candidate = int(distance[route].min(0).argmin())
            remaining.remove(candidate)
            distance[:,candidate]=np.inf
            route.append(candidate)
        from itertools import permutations
        trials = np.array(list(permutations(route)),np.int32)
        groups.append(np.pad(trials[values(trials).argmin()],(0,4-len(route))))
    save(np.array(groups))
    master = Master()
    exact = False
    for step in range(100):
        master.solve()
        if elapsed()>budget-25: return
        if master.price(exact=exact): continue
        if not exact:
            exact = True
            if master.price(): continue

        if not master.separate(): break
    log('root LP estimate',master.bound)
    master.price(650)
    master.solve()
    master.improve()


if __name__=='__main__': main()

"""Full R1-R4 master and greedy replay for one or more locations.

No LP is solved. Parent policy inequalities are minimized analytically over
every continuous (q,u) fiber by enumerating its vertices when L=1. Multi-location
policies are checked by the resource separation routine in master_multi.
"""
import math
from check_common import exact_keys, failure, need, number, numbers, source, start

SOURCE_SHA256 = '3860c4bf6bfb88f264e6b5e320ec74f57b6bc2a342f54806ce1dbf3124459904'


def check(data, result, source_path=None):
    audit = None
    try:
        audit = start(data, result)
        s = source(source_path, SOURCE_SHA256, __file__)
        c = s.validate(numbers(data))
        if c.L > 1:
            from master_multi import verify
            return verify(c, s, result, audit)
        v = result['variables']
        need('d_alp' in v and 'policy' in v, 'Both master solution and returned policy are required')
        h = v['d_alp']['homogeneous_variables']
        need(isinstance(h, dict), 'Missing homogeneous master variables')
        h = {k: number(x) for k, x in h.items()}
        policy = v['policy']; exact_keys(policy, ['eta','tau','rho'], 'policy')
        eta = number(policy['eta'])
        tau = s.read_tensor(numbers(policy['tau']), c, 'policy.tau')
        rho = s.read_matrix(numbers(policy['rho']), c.K, c.L, 'policy.rho')
        for x in tau + rho: audit.ge('policy_nonnegative_price', x)
        mass_terms, costs = [], []
        xm = [[] for _ in range(c.F)]; ym = [[] for _ in range(c.H)]
        expected_keys, recovered = set(), []
        for b, block in enumerate(s.blocks(c)):
            x, y, r, n, z, w, o, H, kappa, a, dmoment = block
            keys = [f'{name}[{b}]' for name in ('m','ubar','qbar','gbar')] + [f'fbar[{b},1]']
            expected_keys.update(keys)
            m, u, q, g, f = [h[k] for k in keys]
            for value in (m,u,q,g,f): audit.ge('master_nonnegative_variables', value)
            audit.ge('master_eq6', f, c.d[0][1]*m)
            audit.row('master_eq9', f+c.d[1][0]*m, q+c.M*(1-w[0])*m)
            audit.eq('master_eq10', g, q+H*m)
            audit.row('master_eq11', g, c.chi*m+u)
            audit.row('master_eq12', u, c.overtime*m)
            mass_terms.append((1-c.gamma)*m)
            for i in range(c.F): xm[i].append(a[i]*m)
            for j in range(c.H): ym[j].append(dmoment[j]*m)
            costs.append(kappa*m+c.U*u+c.Q*q)
            # No time grid: these are all vertices of the exact L=1 fiber.
            lower = max(0., c.d[0][1]+c.d[1][0]-c.M*(1-w[0]))
            upper = c.chi+c.overtime-H
            if lower <= upper:
                vertices = [(lower, max(0., lower+H-c.chi)),
                            (lower, c.overtime), (upper, c.overtime)]
                kink = c.chi-H
                if lower <= kink <= upper:
                    vertices.append((kink, 0.))
                base = kappa-(1-c.gamma)*eta-math.fsum(tau[i]*a[i] for i in range(c.F))-math.fsum(rho[j]*dmoment[j] for j in range(c.H))
                for q0, u0 in vertices:
                    audit.ge('parent_policy_all_fiber_vertices', base+c.U*u0+c.Q*q0)
            if m > 0:
                uu, ff, qq, gg = u/m, f/m, q/m, g/m
                residual, immediate = s.realization_check(c, block, uu, [ff], qq, gg)
                audit.row('positive_mass_original_action', residual, 0)
                recovered.append({'block_id': b, 'beta': m,
                                  'record': s.record(c, block, uu, [ff], qq, gg),
                                  'immediate_cost': immediate,
                                  'transition_expectation': s.tensor(s.expected_next(c,x,n),c)})
        exact_keys(h, expected_keys, 'homogeneous variables')
        audit.eq('master_eq20b', math.fsum(mass_terms), 1)
        for i in range(c.F): audit.ge('master_eq20c', math.fsum(xm[i]), c.b[i])
        for j in range(c.H): audit.ge('master_eq20d', math.fsum(ym[j]), c.mu[j])
        master_objective = math.fsum(costs)
        dual_objective = eta+math.fsum(tau[i]*c.b[i] for i in range(c.F))+math.fsum(rho[j]*c.mu[j] for j in range(c.H))
        audit.eq('master_parent_dual_gap', master_objective, dual_objective)
        supplied = v['d_alp']['beta_records']
        need(isinstance(supplied, list) and len(supplied) == len(recovered), 'Positive-mass recovery completeness')
        for observed, expected in zip(supplied, recovered):
            for field in expected:
                audit.match(observed[field], expected[field], 'master_recovered_'+field)
        if c.observed is None:
            need('greedy' not in v, 'Unexpected greedy result without observed state')
            audit.objective = master_objective
        else:
            need('greedy' in v, 'Missing complete greedy solution')
            gv = v['greedy']['variables']
            keys = []
            r = []; n = []; z = []
            for k in range(c.K):
                key = f'r[{k+1},1]'; keys.append(key); r.append(number(gv[key]))
            for t in range(c.T):
                for k in range(c.K):
                    key = f'n[{t+1},{k+1},1]'; keys.append(key); n.append(number(gv[key]))
            for k in range(c.K):
                key = f'z[{k+1},1]'; keys.append(key); z.append(number(gv[key]))
            keys += ['o[1,1]','w[1]','f[1]','u','q','g']
            exact_keys(gv, keys, 'greedy variables')
            o = [number(gv['o[1,1]'])]; w = [number(gv['w[1]'])]
            f = [number(gv['f[1]'])]; u,q,g = [number(gv[k]) for k in ('u','q','g')]
            for value in r+n+z+o+w+f+[u,q,g]: audit.ge('greedy_nonnegative', value)
            x, y = c.observed
            block = (x,y,tuple(r),tuple(n),tuple(z),tuple(w),tuple(o))
            residual, immediate = s.realization_check(c, block, u, f, q, g)
            audit.row('greedy_all_original_constraints_and_domains', residual, 0)
            ex = s.expected_next(c, x, n)
            audit.objective = immediate+c.gamma*(eta+math.fsum(tau[i]*ex[i] for i in range(c.F))+math.fsum(rho[j]*c.mu[j] for j in range(c.H)))
            audit.match(v['greedy']['record'], s.record(c, block, u, f, q, g), 'greedy_record')
            audit.eq('greedy_immediate_cost', v['greedy']['immediate_cost'], immediate)
            audit.match(v['greedy']['transition_expectation'], s.tensor(ex,c), 'greedy_transition')
        return audit.finish(result, {'source_sha256': SOURCE_SHA256,
            'master_objective_recomputed': master_objective, 'parent_dual_objective_recomputed': dual_objective,
            'complete_continuous_fibers_checked': True, 'published_family_restriction': 'L=1',
            'reported_objective_is_greedy_when_observed_state_present': c.observed is not None})
    except Exception as exc:
        return failure(exc, audit)

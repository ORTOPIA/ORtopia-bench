#!/usr/bin/env python3
"""Generate synthetic treatment scenarios with independently checked dose and safety constraints."""

import copy, hashlib, json, random
import math


TOL = 1e-8


def size_plan(a):
    S, K, M, Dn, Qn = a['S'], a['K'], a['M'], len(a['D']), len(a['Q'])
    A, L, J = S+1, max(0, S-a['tau']), len(a['meal_indices'])
    return {'variables': (4*Dn+4)*A+Qn*A*K+K+(Dn+1)*L*(K+1)+J+M,
            'linear_rows': (4*Dn+4)*A+S+2+Qn*K*(A+1)+(3+Dn+3*Dn*K)*L+4*M,
            'binary_variables': Dn*A+K+L*(K+1)+M,
            'general_integer_variables': J+A}


def coefficients(a):
    Q, K, S = a['Q'], a['K'], a['S']
    D = a['D']
    c = {'log0': {}, 'loginf': {}, 'share': {}, 'g': {}}
    for k in range(1, K+1):
        logs = {q: math.log(a['N0_scenario'][q][str(k)]) for q in Q}
        largest = max(logs.values())
        total = largest + math.log(math.fsum(math.exp(v-largest) for v in logs.values()))
        for q in Q:
            c['log0'][q, k] = logs[q]
            c['loginf'][q, k] = math.log(a['Ninf_scenario'][q][str(k)])
            c['share'][q, k] = logs[q] - total
    for d in D:
        for q in Q:
            for s in range(S):
                c['g'][d, q, s] = a['eta_cancer'][d][q]*math.exp(-a['rho'][d][q]*s*a['h'])
    require(all(math.isfinite(v) for group in c.values() for v in group.values()),
            'Nonfinite derived coefficient')
    return c


class Audit:
    def __init__(self):
        self.groups = {}
        self.violations = []
        self.rows = 0
        self.variables = 0
        self.binaries = 0
        self.integers = 0

    def test(self, family, index, lhs, terms, equality=False, row=True):
        terms = list(terms)
        require(math.isfinite(lhs) and all(math.isfinite(x) for x in terms), 'Nonfinite evaluation')
        rhs = math.fsum(terms)
        scale = 1 + abs(lhs) + math.fsum(abs(t) for t in terms)
        slack = rhs-lhs
        residual = abs(slack) if equality else max(0.0, -slack)
        if row:
            self.rows += 1
        z = self.groups.setdefault(family, {'evaluations': 0, 'max_violation': 0.0,
            'max_normalized_violation': 0.0, 'min_signed_slack': slack,
            'min_normalized_slack': slack/scale, 'active_count': 0,
            'normalization': '1+abs(lhs)+sum(abs(evaluated RHS terms))'})
        z['evaluations'] += 1
        z['max_violation'] = max(z['max_violation'], residual)
        z['max_normalized_violation'] = max(z['max_normalized_violation'], residual/scale)
        z['min_signed_slack'] = min(z['min_signed_slack'], slack)
        z['min_normalized_slack'] = min(z['min_normalized_slack'], slack/scale)
        z['active_count'] += int(abs(slack) <= TOL*scale)
        if residual > TOL*scale:
            self.violations.append({'family': family, 'index': list(index),
                                    'violation': residual, 'normalized_violation': residual/scale})

    def var(self, family, index, value, lb=None, ub=None, kind='C', bound_family=None):
        self.variables += 1
        require(math.isfinite(value), 'Nonfinite variable')
        name = bound_family or family
        if lb is not None:
            self.test(name+'_lower', index, lb, [value], row=False)
        if ub is not None:
            self.test(name+'_upper', index, value, [ub], row=False)
        if kind != 'C':
            self.test(family+'_integrality', index, value, [round(value)], equality=True, row=False)
            self.binaries += int(kind == 'B')
            self.integers += int(kind == 'I')

    def result(self):
        return {'rows_checked': self.rows, 'variables_checked': self.variables,
                'binary_domains_checked': self.binaries, 'general_integer_domains_checked': self.integers,
                'tolerance': TOL, 'families': self.groups, 'violations': self.violations,
                'max_normalized_violation': max(z['max_normalized_violation'] for z in self.groups.values())}


def evaluate(a, c, w, plan):
    """Independent row evaluation, using the supplied build() index scopes."""
    ev = Audit()
    D = a['D']
    S, K, M, h, tau = a['S'], a['K'], a['M'], a['h'], a['tau']
    states, scenarios = range(S+1), range(1, K+1)
    bw, ps = a['derived']['beta_w'], math.log(a['N_surg'])
    expected = {name: set() for name in w}

    def v(f, ix, lb=None, ub=None, kind='C', bound_family=None):
        expected[f].add(ix)
        ev.var(f, ix, w[f][ix], lb, ub, kind, bound_family)

    def eq(f, ix, lhs, terms):
        ev.test(f, ix, lhs, terms, equality=True)

    def le(f, ix, lhs, terms):
        ev.test(f, ix, lhs, terms)

    for d in D:
        for s in states:
            v('U', (d, s), 0, a['beta_rate'][d] if d in ('1','2','3') else None, bound_family='rate_'+d)
            for f in ('C', 'E'):
                v(f, (d, s), 0, a['beta_conc'][d])
            v('Z_E', (d, s), 0, 1, 'B')
            C, E, z = w['C'][d, s], w['E'][d, s], w['Z_E'][d, s]
            le('10b', (d, s), C-a['beta_eff'][d], [E])
            le('10c', (d, s), E, [a['beta_conc'][d]*z])
            le('10d', (d, s), E, [C, -a['beta_eff'][d], a['beta_conc'][d]*(1-z)])
        eq('17c', (d,), w['C'][d, 0], [0])
        for s in range(S):
            eq('17b', (d, s), w['C'][d, s+1],
               [(1-h*a['xi'][d])*w['C'][d, s], w['U'][d, s]/a['V']])
    for q in a['Q']:
        for k in scenarios:
            for s in states:
                v('P', (q, s, k))
            eq('17e', (q, k), w['P'][q, 0, k], [c['log0'][q, k]])
            for s in range(S):
                p = w['P'][q, s, k]
                eq('17d', (q, s, k), w['P'][q, s+1, k],
                   [p, h*a['Lambda']*c['loginf'][q, k], -h*a['Lambda']*p] +
                   [-h*c['g'][d, q, s]*w['E'][d, s] for d in D])
            le('17g', (q, k), w['P'][q, S, k],
               [ps, c['share'][q, k], math.log(a['Ninf'][q])*(1-w['Z_surg'][k,])])
    for k in scenarios:
        v('Z_surg', (k,), 0, 1, 'B')
    le('17h', (), 1-a['epsilon'], [a['mu'][k-1]*w['Z_surg'][k,] for k in scenarios])
    eq('WBC_initial', (), w['NW'][0,], [a['Nw0']])
    for s in states:
        v('NW', (s,), max(0, bw), a['Nw0'])
        for f, subtype in [('N_neu', 'neu'), ('N_lym', 'lym')]:
            v(f, (s,), max(0, a['beta_'+subtype]))
            eq(subtype+'_fraction', (s,), w[f][s,], [a['theta_'+subtype]*w['NW'][s,]])
    for s in range(S):
        nw = w['NW'][s,]
        terms = [nw, h*a['upsilon_w'], -h*a['nu_w']*nw]
        if s < tau:
            eq('WBC_pre_delay', (s,), w['NW'][s+1,], terms)
            continue
        eq('13a', (s,), w['NW'][s+1,], terms+[-h*a['eta_w'][d]*w['B'][d, s] for d in D])
        for j in range(K+1):
            v('Z_w', (s, j), 0, 1, 'B')
        center_terms = [bw]+[j*a['Delta']*w['Z_w'][s, j] for j in range(1, K+1)]
        le('13b', (s,), nw, center_terms+[a['Delta']/2])
        le('13c', (s,), -nw, [-x for x in center_terms]+[a['Delta']/2])
        eq('13d', (s,), math.fsum(w['Z_w'][s, j] for j in range(K+1)), [1])
        for d in D:
            v('B', (d, s))
            eq('13e', (d, s), w['B'][d, s],
               [(bw+j*a['Delta'])*w['V'][d, s, j] for j in range(1, K+1)])
            for j in range(1, K+1):
                ix = (d, s, j)
                v('V', ix, 0, a['beta_conc'][d])
                val, z, delayed = w['V'][ix], w['Z_w'][s, j], w['C'][d, s-tau]
                le('13f', ix, val, [a['beta_conc'][d]*z])
                le('13g', ix, val, [delayed])
                le('13h', ix, delayed+a['beta_conc'][d]*(z-1), [val])
    for s in a['meal_indices']:
        v('Z_1_pill', (s,), 0, kind='I')
    for s in states:
        v('Z_3_pill', (s,), 0, kind='I')
    for m in range(1, M+1):
        v('Z_2_rest', (m,), 0, 1, 'B')
    for d, f in [('1', 'Z_1_pill'), ('3', 'Z_3_pill')]:
        for s in states:
            if s in a['meal_indices']:
                eq('A'+d+'_pill', (s,), w['U'][d, s], [a['alpha_pill'][d]*w[f][s,]])
            else:
                eq('A'+d+'_nonmeal', (s,), w['U'][d, s], [0])
        for m, day in enumerate(a['day_indices'], 1):
            le('A'+d+'_daily', (m,), math.fsum(w['U'][d, s] for s in day), [a['beta_cum'][d]])
    for m, day in enumerate(a['day_indices'], 1):
        le('A2_daily', (m,), math.fsum(w['U']['2', s] for s in day),
           [a['beta_cum']['2']*(1-w['Z_2_rest'][m,])])
        last = min(a['alpha_rest']['2'], M-m)
        le('A2_rest_window', (m,), math.fsum(1-w['Z_2_rest'][m+j,] for j in range(last+1)), [1])
    for f in w:
        require(set(w[f]) == expected[f], 'Witness shape mismatch: '+f)
    require(ev.variables == plan['variables'] and ev.rows == plan['linear_rows'], 'Evaluator count mismatch')
    require(ev.binaries == plan['binary_variables'] and ev.integers == plan['general_integer_variables'], 'Domain count mismatch')
    return ev.result()


def check_flat(a, witness):
    require(type(a['tau']) is int and 0 <= a['tau'] <= a['S'], 'tau outside written finite-horizon recurrence scope')
    require(len(a['day_indices']) == a['M'] and all(a['day_indices']), 'Empty or missing day in partition')
    require(sorted(s for day in a['day_indices'] for s in day) == list(range(a['S']+1)), 'Day sets must form the stated partition')
    result = evaluate(a, coefficients(a), witness, size_plan(a))
    result['objective_original'] = math.fsum(witness['P'][q,a['S'],1] for q in a['Q'])
    result['max_absolute_violation'] = max(g['max_violation'] for g in result['families'].values())
    result['passed'] = not result['violations'] and result['max_absolute_violation'] <= 1e-6
    return result


def require(ok,msg):
    if not ok: raise ValueError(msg)


def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()


def nested(w):
    out={}
    for f,group in w.items():
        root=out.setdefault(f,{})
        for index,value in group.items():
            node=root
            for part in index[:-1]: node=node.setdefault(str(part),{})
            node[str(index[-1])]=value
    return out


def freeze_projection(a):
    excluded={'metadata','N_surg','beta_neu','beta_conc','beta_rate','beta_cum','derived'}
    result={k:v for k,v in a.items() if k not in excluded}
    result['derived']={k:v for k,v in a['derived'].items() if k!='P_surg'}
    return result


def base_data(seed,S,K,Qn):
    r=random.Random(seed); u=r.uniform
    D,Q,M=['1','2','3'],['q'+str(i+1) for i in range(Qn)],S//4
    a={'S':S,'K':K,'D':D,'Q':Q,'M':M,'h':.25,'T':S/4,'tau':1,'t_w':.25,
       'V':u(1.5,2),'Lambda':u(.12,.25),'epsilon':u(.08,.16)}
    a['day_indices']=[list(range(4*m,4*m+4)) for m in range(M)]; a['day_indices'][-1].append(S)
    a['meal_indices']=[4*m+i for m in range(M) for i in (1,2,3)]
    # Two different single-scenario exclusions fit the risk budget.
    tails=[a['epsilon']*u(.55,.68),a['epsilon']*u(.7,.82)]
    head=[u(1,1.15) for _ in range(K-2)]
    weights=[v*(1-sum(tails))/sum(head) for v in head]+tails
    r.shuffle(weights)
    a['mu']=[x/math.fsum(weights) for x in weights]
    a['pi']=[[u(0,1) for _ in Q] for _ in range(K)]
    a['N0_scenario']={q:{str(k):u(30,70) for k in range(1,K+1)} for q in Q}
    a['Ninf_scenario']={q:{str(k):u(400,700) for k in range(1,K+1)} for q in Q}
    a['Ninf']={q:u(500,800) for q in Q}
    a['xi']={d:u(.6,1) for d in D}; a['beta_eff']={d:u(.003,.009) for d in D}
    a['eta_cancer']={d:{q:u(.3,.7) for q in Q} for d in D}
    a['rho']={d:{q:u(.02,.08) for q in Q} for d in D}
    a['alpha_pill']={d:u(.2,.3) for d in ('1','3')}; a['alpha_rest']={'2':1}
    a['theta_neu'],a['theta_lym']=u(.45,.55),u(.22,.28)
    bw,a['Nw0']=u(2,2.4),u(9.5,10.5); a['Delta']=(a['Nw0']-bw)/K
    # Low grid origin is fixed by one safety threshold before constructing treatment.
    a['beta_lym']=a['theta_lym']*bw; a['nu_w']=u(.08,.12); a['upsilon_w']=a['nu_w']*a['Nw0']
    a['eta_w']={d:u(2,2.5)/S for d in D}
    a['derived']={'t':[s*a['h'] for s in range(S+1)],'beta_w':bw,'Pinf':{q:math.log(a['Ninf'][q]) for q in Q}}
    dose={d:[0.]*(S+1) for d in D}
    for m in range(M):
        for d in ('1','3'):
            for s in (4*m+1,4*m+2): dose[d][s]=a['alpha_pill'][d]
        if m%2==0: dose['2'][4*m]=u(.35,.45)
    return a,dose


def propagate(a,dose):
    """Construct full trajectories; distinct from row-substitution validator."""
    S,K,h,tau,D=a['S'],a['K'],a['h'],a['tau'],a['D']; c=coefficients(a)
    w={f:{} for f in ('U','C','E','Z_E','P','Z_surg','NW','N_neu','N_lym','B','V','Z_w','Z_1_pill','Z_2_rest','Z_3_pill')}
    for d in D:
        for s in range(S+1): w['U'][d,s]=dose[d][s]
        w['C'][d,0]=0.
        for s in range(S): w['C'][d,s+1]=w['C'][d,s]-h*a['xi'][d]*w['C'][d,s]+dose[d][s]/a['V']
        for s in range(S+1):
            x=w['C'][d,s]-a['beta_eff'][d]; w['E'][d,s],w['Z_E'][d,s]=max(0,x),int(x>0)
    for q in a['Q']:
        kill_by_step=[math.fsum(a['eta_cancer'][d][q]*math.exp(-a['rho'][d][q]*s*h)*w['E'][d,s] for d in D) for s in range(S)]
        for k in range(1,K+1):
            p=math.log(a['N0_scenario'][q][str(k)]); w['P'][q,0,k]=p
            for s in range(S):
                kill=kill_by_step[s]
                p+=h*(a['Lambda']*(math.log(a['Ninf_scenario'][q][str(k)])-p)-kill); w['P'][q,s+1,k]=p
    nw=a['Nw0']; w['NW'][0,]=nw
    for s in range(S):
        tox=0.
        if s>=tau:
            jstar=min(K,max(0,int(math.floor((nw-a['derived']['beta_w'])/a['Delta']+.5))))
            for j in range(K+1): w['Z_w'][s,j]=int(j==jstar)
            for d in D:
                for j in range(1,K+1): w['V'][d,s,j]=w['C'][d,s-tau] if j==jstar else 0.
                w['B'][d,s]=(a['derived']['beta_w']+jstar*a['Delta'])*w['C'][d,s-tau] if jstar>0 else 0.
            tox=math.fsum(a['eta_w'][d]*w['B'][d,s] for d in D)
        nw+=h*(a['upsilon_w']-a['nu_w']*nw-tox); w['NW'][s+1,]=nw
    for s in range(S+1):
        w['N_neu'][s,]=a['theta_neu']*w['NW'][s,]; w['N_lym'][s,]=a['theta_lym']*w['NW'][s,]
        w['Z_3_pill'][s,]=round(dose['3'][s]/a['alpha_pill']['3']) if s in a['meal_indices'] else 0
    for s in a['meal_indices']: w['Z_1_pill'][s,]=round(dose['1'][s]/a['alpha_pill']['1'])
    for m,day in enumerate(a['day_indices'],1): w['Z_2_rest'][m,]=int(not any(dose['2'][s]>0 for s in day))
    if 'N_surg' in a:
        for k in range(1,K+1): w['Z_surg'][k,]=int(max(w['P'][q,S,k]-c['share'][q,k] for q in a['Q'])<=math.log(a['N_surg']))
    return w


def target_quantile(a,w):
    c=coefficients(a); S=a['S']
    vals=[max(w['P'][q,S,k]-c['share'][q,k] for q in a['Q']) for k in range(1,a['K']+1)]
    mass=0.
    for v,weight in sorted(zip(vals,a['mu'])):
        mass+=weight
        if mass+1e-14>=1-a['epsilon']: return v
    raise ValueError('Incomplete support')


def construct(size,index,seed,S,K,Qn,source_hash):
    a,dose=base_data(seed,S,K,Qn); frozen=digest(freeze_projection(a)); w=propagate(a,dose)
    prehash=digest(nested(w)); zero_dose={d:[0.]*(S+1) for d in a['D']}; zero=propagate(a,zero_dose)
    # Only these explicitly listed constraint bounds are fitted after the full witness.
    a['beta_rate']={d:max(dose[d])/.85 for d in ('1','2','3')}
    a['beta_cum']={d:max(math.fsum(dose[d][s] for s in day) for day in a['day_indices'])/.85 for d in ('1','2','3')}
    a['beta_conc']={d:max(w['C'][d,s] for s in range(S+1))/.85 for d in a['D']}
    minimum=min(w['NW'].values()); decline=a['Nw0']-minimum
    require(.04<decline/a['Nw0']<.45,'WBC decline must be substantive and safe')
    stronger=copy.deepcopy(dose); stronger['2']=[1.15*x for x in stronger['2']]
    alt_pre=propagate(a,stronger)
    contrast_gap=minimum-min(alt_pre['NW'].values())
    require(contrast_gap>1e-5,'Frozen base does not have a selective stronger-dose contrast')
    floor=minimum-min(.025*decline,.5*contrast_gap)
    require(floor>a['derived']['beta_w']+a['Delta']/2,'Safety floor must avoid ambiguous zero bin')
    a['beta_neu']=a['theta_neu']*floor
    qt,qz=target_quantile(a,w),target_quantile(a,zero); require(qz-qt>1e-5,'Treatment impact absent')
    a['derived']['P_surg']=qt+.25*(qz-qt); a['N_surg']=math.exp(a['derived']['P_surg'])
    require(digest(freeze_projection(a))==frozen,'Frozen primitives changed')
    require(abs(min(a['beta_neu']/a['theta_neu'],a['beta_lym']/a['theta_lym'])-a['derived']['beta_w'])<1e-12,'Grid origin changed')
    del w, zero, alt_pre
    w=propagate(a,dose); audit=check_flat(a,w); require(audit['passed'],'Witness: '+repr(audit['violations']))
    zero=propagate(a,zero_dose); za=check_flat(a,zero)
    require({v['family'] for v in za['violations']}=={'17h'},'Zero-treatment must fail only coverage')
    stronger=copy.deepcopy(dose); stronger['2']=[1.15*x for x in stronger['2']]
    alt=propagate(a,stronger); aa=check_flat(a,alt)
    require({v['family'] for v in aa['violations']}=={'N_neu_lower'},'Stronger treatment must fail only WBC safety: '+repr(aa['violations']))
    require(min(alt['NW'].values())<floor-1e-5,'Toxicity contrast too weak')
    margins=[]
    for s in range(a['tau'],S):
        distances=[abs(alt['NW'][s,]-(a['derived']['beta_w']+j*a['Delta'])) for j in range(K+1)]
        require(sum(x<=a['Delta']/2+1e-10 for x in distances)==1,'Alternative selector not unique')
        margins.append(a['Delta']/2-min(distances))
    quality={'version':2,'frozen_base_sha256':frozen,'witness_sha256_before_adjustable_bounds':prehash,
      'immutable_fields':sorted(freeze_projection(a)),
      'post_witness_adjustable_fields':['beta_rate','beta_cum','beta_conc','beta_neu','N_surg','derived.P_surg'],
      'construction_order':['freeze biological/scenario/grid primitives and one safety floor','construct full nonzero three-drug witness',
        'fit 85% utilization caps and selective safety/surgery thresholds','independent full original-row substitution','isolate safety and surgery negative alternatives'],
      'witness':nested(w),'witness_audit':audit,
      'constraint_effectiveness':{
        'wbc':{'alternative_description':'Increase all docetaxel doses 15%; retain oral regimens and propagate all variables.',
          'alternative':nested(alt),'audit':aa,'only_failed_family':'N_neu_lower','all_other_rows_pass':True,
          'unique_grid_selector_at_every_post_delay_step':True,'minimum_unique_bin_margin':min(margins),
          'no_alternate_WBC_extension_argument':'Given C and NW[0], each uniquely eligible grid cell fixes all V and B, hence next NW by (13a). Induction rules out an alternative WBC extension of these doses.',
          'witness_min_NW':minimum,'safety_floor_NW':floor,'alternative_min_NW':min(alt['NW'].values()),'relative_witness_decline':decline/a['Nw0']},
        'surgery':{'alternative_description':'All doses zero; maximal valid surgery indicators.',
          'alternative':nested(zero),'audit':za,'only_failed_family':'17h','treated_quantile':qt,'zero_quantile':qz,'interpolation_fraction':.25},
        'capacity':{'witness_peak_rate_utilization':{d:.85 for d in a['D']},'witness_peak_daily_utilization':{d:.85 for d in a['D']},
          'witness_peak_concentration_utilization':{d:.85 for d in a['D']},'claim':'Tight positive caps; not claiming each individual cap is independently nonredundant.'}},
      'source_caveats':['Printed B positive-level-only sum retained: level zero gives B=0.','Unindexed Pinf distinct from scenario-indexed Ninf.','Same K used in both roles as unchanged LaTeX.'],
      'synthetic_assumptions':['Three-drug generated profile; core supports additional drugs without invented Appendix A rules.',
        'h=.25, tau=1, day/meal positions are benchmark choices.','Equilibrium WBC and endpoint-aligned grid are generator choices, not solver restrictions.',
        'No clinical calibration or original experiment reproduction claimed.'],
      'optimizer_called':False}
    a['metadata']={'instance_id':f'{size}_{index:02d}','size':size,'scale':S,'seed':seed,'generator':'code',
      'generation_validation':{'explicit_feasible_witness_constructed':True,'explicit_feasible_witness_numerically_checked':True,
         'witness':quality['witness'],'witness_audit':audit,'size_plan':size_plan(a),'quality_contract':quality},
    }
    return a


def generate(seed,scale="large"):
    S,K,Q={'small':(4,4,2),'medium':(8,5,5),'large':(12,6,19231)}[scale]
    d=construct(scale,1,seed,S,K,Q,None)
    del d['metadata']
    return d,{}


PROBLEM = "P0437"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])

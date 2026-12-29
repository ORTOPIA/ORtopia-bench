"""Independent exact rational Bellman and flow certificate for the native table."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def evaluate(x,d):
    a=x['model_data']
    def parse(v):return F(str(v))
    assert x['native_scope']=='clock-demand-availability' and a['horizon_hours']==12
    gamma=parse(a['gamma'])
    assert gamma==F(97,100)
    acts=a['actions']
    assert len(acts)==216
    options={(tuple(t['price_per_km']),tuple(t['wage_per_km'])) for t in acts}
    assert options==set(product(product((2.4,2.8,3.3),repeat=3),product((1.3,1.65),repeat=3)))
    states={z['id']:z for z in a['states']}
    times={f'{h}_{i}_{j}':h for h,i,j in product(range(12),range(3),range(3))}
    assert len(states)==len(a['states'])==109 and states['terminal']['time']==12
    assert set(states)==set(times)|{'terminal'}
    assert all(states[k]['time']==t for k,t in times.items())
    mu={k:parse(v) for k,v in a['initial_distribution'].items()}
    assert set(mu)=={k for k,t in times.items() if not t} and min(mu.values())>=0 and sum(mu.values())==1
    assert set(a['transition_reward'])==set(times)
    assert set(d)=={'policy','objective','values'} and set(d['policy'])==set(times) and set(d['values'])==set(states)
    values={k:parse(v) for k,v in d['values'].items()}
    assert values['terminal']==0
    selected={};gaps={};edges=0;rows=0
    for k,t in times.items():
        src=states[k];pol=d['policy'][k]
        assert all(len(src[n])==3 and all(type(b)==int and b>=0 for b in src[n]) for n in ('vacant','occupied','previous_demand','open_requests'))
        assert sum(src['vacant'])+sum(src['occupied'])==180
        assert type(pol)==list and len(pol)>0
        mass={}
        for j,v in pol:
            assert type(j)==int and 0<=j<216 and j not in mass and parse(v)>0
            mass[j]=parse(v)
        assert sum(mass.values())==1,'policy normalization'
        chosen=[];action_values=[]
        table=a['transition_reward'][k]
        assert len(table)==216
        for j,r in enumerate(table):
            assert len(r['expected_served'])==3
            assert all(0<=n<=cap for n,cap in zip(r['expected_served'],src['open_requests']))
            succ={item['state']:parse(item['probability']) for item in r['next']}
            assert len(succ)==len(r['next']) and sum(succ.values())==1 and min(succ.values())>=0
            assert all((q=='terminal' if t==11 else q in times and times[q]==t+1) for q in succ),'clock progression'
            reward=parse(r['reward'])
            value=reward+gamma*sum(v*values[q] for q,v in succ.items())
            if j in mass:chosen.append((mass[j],reward,succ))
            action_values.append(value)
            rows+=1;edges+=len(succ)
        assert sum(v*action_values[j] for j,v in mass.items())==values[k],'Bellman policy evaluation'
        selected[k]=chosen;gaps[k]=max(action_values)-values[k]
    # Independently propagate one occupation distribution from time zero.
    objective=F(0);forward=mu;served=[]
    for h in range(12):
        nxt=defaultdict(F)
        period=F(0)
        for k,visits in forward.items():
            assert times[k]==h
            for share,reward,successors in selected[k]:
                period+=visits*share*reward
                for q,p in successors.items():nxt[q]+=visits*share*p
        assert sum(nxt.values())==1
        forward=nxt;objective+=gamma**h*period;served.append(float(period))
    assert forward=={'terminal':F(1)}
    assert objective==sum(q*values[k] for k,q in mu.items())==parse(d['objective']),'forward/backward objective'
    assert min(gaps.values())>=0
    return dict(value=float(objective),exact_objective=str(objective),row_count=rows,transition_edges=edges,states=109,action_count=216,checked_policy_equalities=len(times),terminal_mass=1,expected_stage_rewards=served,positive_bellman_gaps=sum(g>0 for g in gaps.values()),optimality_checked=max(gaps.values())==0)

def check(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0115' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
            raise ValueError("Wrong instance or candidate digest")
        if packet['scope']!='native':raise ValueError('Wrong model scope')
        r=evaluate(json.loads(raw),packet['decisions'])
        assert isinstance(r,dict) and 'value'in r
        if r['value'] is not None:assert math.isfinite(float(r['value']))
        if 'native'=='batch':assert r['value'] is None and int(r['row_count'])>0
        json.dumps(r,allow_nan=False)
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError) as exc:
        return {'passed':False,'category':'invalid_candidate','reason':str(exc)[:320]or 'Invalid original-model submission'}
    r=dict(r)
    if 'native'=='blocked':
        assert r['value'] is None
        r.update(passed=False,category='certified_conflict',certificate_checked=True,optimality_checked=False,scope='model inconsistency certificate')
    else:
        r.update(passed=True,category='verified',scope='native')
        r.setdefault('optimality_checked',False)
    return r

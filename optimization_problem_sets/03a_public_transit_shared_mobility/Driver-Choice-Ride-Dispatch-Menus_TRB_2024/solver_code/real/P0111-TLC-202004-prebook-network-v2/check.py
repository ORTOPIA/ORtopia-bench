"""Portable builder and strict checker. Python 3.10+. Only the solver requires third-party libraries."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter, defaultdict
from hashlib import sha256
import copy, json, math, statistics, sys

ROOT = Path(__file__).resolve().parent
PUB = ROOT / 'public'
def fail_if(bad, msg):
    if bad:
        raise ValueError(msg)

def unique(items):
    o = dict(items)
    fail_if(len(o) != len(items), 'duplicate JSON field')
    return o

def encode(o):
    return (json.dumps(o, ensure_ascii=False, allow_nan=False, separators=(',', ':'))+'\n').encode()

def read(f):
    return json.loads(f.read_bytes(), object_pairs_hook=unique, parse_constant=lambda c: fail_if(True, 'nonfinite number'))

def pinned(f, h):
    path = ROOT / f
    fail_if(sha256(path.read_bytes()).hexdigest()!=h, 'source hash '+f)
    return read(path)

def doc(f, o):
    f.write_bytes((json.dumps(o, ensure_ascii=False, indent=2, allow_nan=False)+'\n').encode())

def array(xs, n, msg, lo=None, hi=None):
    fail_if(type(xs)!=list or len(xs)!=n, msg+' length')
    if lo is not None:
        fail_if(any(type(x)!=int or not lo<=x<=hi for x in xs), msg+' integer domain')

def run(mode=None):
    mode = mode or (sys.argv[1] if len(sys.argv)>1 else 'example.json')
    build = mode=='--build'
    d = generate()
    payload = encode(d)
    digest = sha256(payload).hexdigest()
    meta = dict(problem_id=PID, instance_id=IID, instance_sha256=digest)
    if build:
        PUB.mkdir(exist_ok=True)
        (PUB/'instance.json').write_bytes(payload)
        (PUB/'problem.md').write_bytes((PROBLEM.strip()+'\n\n'+DETAILS.strip()+'\n').encode())
        doc(PUB/'solution_template.json',dict(**meta,**TEMPLATE))
        import time
        sys.path.insert(0,str(ROOT))
        from solve import optimize
        start=time.perf_counter()
        chosen,report=optimize(d)
        seconds=round(time.perf_counter()-start,4)
        fail_if(seconds>3600,'solve time')
        (ROOT/'example.json').write_bytes(encode(dict(**meta,**chosen)))
    fail_if((PUB/'instance.json').read_bytes()!=payload, 'instance mismatch')
    fail_if(encode(read(PUB/'solution_template.json'))!=encode(dict(**meta,**TEMPLATE)), 'template mismatch')
    def check(s):
        fail_if(type(s)!=dict or set(s)!=set(meta)|set(TEMPLATE), 'solution fields')
        fail_if(any(s[k]!=v for k,v in meta.items()), 'submission binding')
        return evaluate(d,s)
    f = ROOT/'example.json' if build or mode=='--selftest' or len(sys.argv)==1 else Path(mode)
    s = read(f)
    result = check(s)
    receipt = dict(**meta, feasible=True, **result)
    if build or mode=='--selftest':
        tests = {}
        def reject(tag, mutate, keyword):
            bad = copy.deepcopy(s)
            mutate(bad)
            try:
                check(bad)
            except ValueError as e:
                fail_if(keyword not in str(e), 'unexpected rejection '+repr(e))
                tests[tag] = str(e)
                return
            raise RuntimeError('counterexample accepted '+tag)
        reject('wrong_instance',lambda a:a.update(instance_sha256='0'*64),'binding')
        reject('missing_decision',lambda a:a.pop(next(iter(TEMPLATE))),'fields')
        negative(d, s, reject)
        audit = dict(**receipt, source=d['source'], model_change=CHANGE, note=NOTE,
                     rejected_counterexamples=tests, example_sha256=sha256(f.read_bytes()).hexdigest(),
                     checker_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                     public_files={p.name: sha256(p.read_bytes()).hexdigest() for p in sorted(PUB.glob('*')) if p.is_file()})
        fail_if(min(audit['variables'],audit['constraints'])<=10000, 'undersize')
        audit['solver_sha256']=sha256((ROOT/'solve.py').read_bytes()).hexdigest()
        if not build:
            archive=read(ROOT/'audit.json')
            report={k:archive[k] for k in ('solve_status','method','bound','limitations','metrics')}
            seconds=archive['seconds']
        audit.update(report,seconds=seconds)
        fail_if(audit['solve_status'] not in ('FEASIBLE','OPTIMAL'),'status')
        if build:
            doc(ROOT/'audit.json',audit)
        else:
            fail_if(audit!=read(ROOT/'audit.json'),'stale audit')
        receipt['rejected_counterexamples']=len(tests)
    print(json.dumps(receipt,ensure_ascii=False))

DETAILS = """
### 提交与复核

按 solution_template.json 保留题号、实例号与实例文件的 SHA-256，将其余占位改成完整决策。数组从 0 编号，整数不接受布尔值、小数或字符串。不接收缺项、重复键、多余字段或自报目标。以检查器按输入重算的得分为准。随附解的求解状态和界见 audit.json。

在题目目录使用 Python 3.10 或更高版本运行 python check.py 复核 example.json。运行 python check.py 路径 可检查另一份提交。运行 python check.py --selftest 检查回执及反例。运行 python solve.py 或 python check.py --build 可用随附并锁定哈希的历史输入重新生成本扩展版及回执，不改动上游数据。复现时不需联网。
"""

PID='P0111'
IID='P0111-TLC-202004-prebook-network-v2'
OLD='4ad84fe5eadc4015f65a54a7ac838df7f97b172c366d5bb794e9c0f6a7386ac9'
TRIPS='18afcd654cfbc37eedc556172ac06bbc1d28d29591ce173abd1615e680f0a323'
CHANGE='独立预约扩展版。保留多项选择和多司机竞争目标，按逐行程时长、时钟、路线匹配评估每个备选配对，并让次日同一小时与邻窗在同一菜单上竞争，a=5，b=4。'
NOTE='实测是已完成请求的脱敏时空记录。上日行程映射成次日预约运力机会、偏好分组与时间折扣均是规划假设。没有实际司机身份或接受记录。'
TEMPLATE={'menus':[]}
PROBLEM="""
# P0111 · 纽约双区预约订单菜单

这是一个统一求解的预约派单扩展实例。使用 2020 年 4 月 16–30 日 NYC TLC 的 HV0003 两区已完成行程，区域索引 0、1 对应 35、76。每天按 07–20 点各小时开头 50 分钟的 14 个历史窗口采样。orders 是 17–30 日的订单，每行给出预约窗口 w、窗内请求秒数 t、起点 o、终点 z。订单下标是数组位置，同秒记录保留原顺序。drivers 每行是预约司机机会的首选窗口 w、出发区 l、偏好类别 k、上次请求时刻 τ（窗内秒）、上次请求至下车时长 v（秒）、上次出发区 g。各窗口的当地时间按 slots 解释。

运力为反事实供给假设。将 16–29 日每条历史行程转为次日同一小时的一次预约机会，以上次终点为出发区。将上次行程起点、终点、请求至下车间隔是否达到上日中位数三个二元值依次作为高、中、低位生成类别 k。每个机会是不同的预约名额，不能据此推断司机身份或利用率。订单的类别 c=1[o≠z] 是跨区长行程代理。沿用原 P0111 八组偏好表 weights 作为规划参数，未用 TLC 的司机选择数据估计。预约竞争是事前决策，没有读取所选订单的下车时刻。

司机 d 可选首选窗口、紧随其后的一个营业窗口以及下一日相同时段，即窗口差 Δ∈{0,1,14} 且在样本内。一个名额只触发一次选择，不能在相邻窗口重复接单。晚间末班的后一营业窗是次晨首班。令 E 为全部允许配对。每个 (d,j)∈E 有一个二元展示决策 x[d,j]，其他配对不建列。每个窗口除最早者都与其前窗共享候选司机。每个司机的菜单满足 Σ_j x[d,j] ≤ b=4，每个订单的曝光满足 Σ_d x[d,j] ≤ a=5。空菜单可行。

记 δ=0 当 l=o，否则为 travel_seconds[l]。将跨区实载时间的训练中位数用作接驾秒数近似。令 M=route_medians[首选窗日期序号][2o+z]，来自首选日之前一天相同起讫区的请求至下车中位秒数，半秒向下取整。只用历史路线信息。首选窗与候选窗的预约时刻偏差 A=|3600(Δ mod 14)+t−τ|，Δ=14 有额外跨日折扣 4/5。吸引力为

$ u_{dj}=weights[k,c] · 600/(600+δ) · 10800/(10800+A) · (1800+v)/(1800+v+|v−M|) · (5+1[z=g])/5 · (5−1[Δ=14])/5. $

两个时间尺度分别表示 600 秒的接驾折扣和 3 营业小时的预约延迟折扣。停业时长不计入后者。用时贴近历史行程、返程偏好与跨日折扣为规划假设，无法从匿名日志推断司机身份和真实偏好。司机以质量 1 拒单，各司机独立且至多接受一单。令

$$ p_{dj}=u_{dj} x_{dj}/(1+Σ_i u_{di}x_{di}). $$

最大化至少有一人接受的不同订单期望数

$$ F(x)=Σ_j [1-∏_{d:(d,j)∈E}(1-p_{dj})]. $$

多个司机同时接受时由接驾距离最近者获得，同距按下标决胜，只计一次。menus 为按司机编号排列的数组，每项是该司机展示的订单下标列表，不允许重复。空菜单写 []，不可省略司机。
"""
def generate():
    raw=pinned('original.json',OLD)
    tlc=pinned('trips.json',TRIPS)
    W=tlc['windows']
    fail_if(len(W)!=210 or sum(len(w['requests'])for w in W)!=11864,'panel')
    drivers=[]
    orders=[]
    med=[]
    routes=[]
    for day in range(14):
        mid=statistics.median(y-t for w in W[day*14:(day+1)*14] for t,y,o,z in w['requests'])
        med.append(mid)
        routes.append([int(statistics.median(y-t for w in W[day*14:(day+1)*14] for t,y,o,z in w["requests"] if o*2+z==g))for g in range(4)])
        for j in range(14):
            i=day*14+j
            fail_if(W[i]['start_civil'][11:]!=W[i+14]['start_civil'][11:], 'daily alignment')
            for t,y,o,z in W[i]['requests']:
                drivers.append([i,z,4*o+2*z+int(y-t>=mid),t,y-t,o])
            for t,y,o,z in W[i+14]['requests']:
                orders.append([i,t,o,z])
    return dict(problem_id=PID,instance_id=IID,source=dict(**tlc['source'],operator=tlc['operator'],real_requests=11864,
        historical_panel_sha256=TRIPS,profile_input_sha256=OLD,training_window=tlc['training_window']),
        zones=tlc['zones'],slots=[w['start_civil']for w in W[14:]], travel_seconds=tlc['travel_seconds'],
        a=5,b=4,decline_attractiveness=1,weights=raw['attractiveness_by_driver_and_order_class'],
        route_medians=routes,supply_day_medians_seconds=med,drivers=drivers,orders=orders)
def evaluate(d,s):
    M=s['menus']
    O=d['orders']
    D=d['drivers']
    array(M,len(D),'menus')
    oc=Counter(x[0]for x in O)
    dc=Counter(x[0]for x in D)
    n=len(d['slots'])
    m=sum(dc[w]*(oc[w]+oc[w+1]+oc[w+14])for w in range(n))
    fail_if(not(all(dc[w]>d['a'] and oc[w]>d['b']for w in range(n))), 'vacuous row')
    weight=[[F(v)for v in a] for a in d['weights']]
    exposure=[0]*len(O)
    no_accept=[F(1)]*len(O)
    for i,((w,l,k,t0,v,g),js) in enumerate(zip(D,M)):
        fail_if(type(js)!=list or len(js)>d['b'],f'menu size {i}')
        array(js,len(js),f'menu {i}',0,len(O)-1)
        fail_if(len(set(js))!=len(js),f'duplicate order {i}')
        terms={}
        for j in js:
            y,t,o,z=O[j]
            fail_if(y-w not in (0,1,14), f'ineligible {i} {j}')
            exposure[j]+=1
            fail_if(exposure[j]>d['a'],f'exposure {j}')
            dead=0 if o==l else d['travel_seconds'][l]
            Q=d['route_medians'][w//14][2*o+z]
            delta=abs(3600*((y-w)%14)+t-t0)
            terms[j]=(weight[k][int(o!=z)]*F(600,600+dead)*F(10800,10800+delta)*
                      F(1800+v,1800+v+abs(v-Q))*F(5+(z==g),5)*F(5-(y==w+14),5))
        Z=1+sum(terms.values())
        for j,u in terms.items():
            no_accept[j]*=1-u/Z
    score=round(math.fsum(float(1-prob) for prob in no_accept),9)
    return dict(variables=m,constraints=len(D)+len(O),objective=score,objective_sense='max',
        distinct_profiles=len(set(tuple(x)for x in D)),cross_day_offers=sum(O[j][0]-D[i][0]==14 for i,row in enumerate(M)for j in row),
        decision_unit='eligible binary offer',menu_rows=len(D),exposure_rows=len(O),
        degree_lower_bounds=[min(oc.values()),min(dc.values())],exposure_five=exposure.count(5),
        menus_full=sum(len(js)==d['b']for js in M),displays=sum(exposure),
        size_certificate='配对图连通。单边展示证实每列可变。任一司机独展五单、或六个不同司机只展同一单，可逐行单独违背菜单或曝光限制。')
def negative(d,s,reject):
    reject('repeated_order',lambda a:a['menus'].__setitem__(0,[0,0]),'duplicate')
    reject('oversize',lambda a:a['menus'].__setitem__(0,list(range(5))),'menu size')
    reject('calendar',lambda a:a['menus'].__setitem__(0,[len(d['orders'])-1]),'ineligible')
    reject('boolean',lambda a:a['menus'].__setitem__(0,[True]),'integer domain')
    reject('six_exposures',lambda a:a.update(menus=[[0]]*6+[[]]*(len(d['drivers'])-6)),'exposure')


if __name__=='__main__':
    try:
        run()
    except (ValueError, OSError, TypeError, OverflowError, RecursionError) as e:
        print(json.dumps(dict(feasible=False,error=str(e)),ensure_ascii=False))
        sys.exit(1)

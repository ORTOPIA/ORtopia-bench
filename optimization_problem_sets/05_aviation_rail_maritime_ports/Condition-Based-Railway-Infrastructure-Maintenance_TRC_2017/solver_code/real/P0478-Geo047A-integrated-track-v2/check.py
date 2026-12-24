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

PID='P0478'
IID='P0478-Geo047A-integrated-track-v2'
OLD='42b85f634f9bac8a0d5221a3bb067584a36ef0775fa81deec72a513e977c2a5c'
SCREEN='c0ff21aeb6355369a7b06e908ce07f8d3d373dcd326ebeda27f22d3b09530d16'
META='8e10f08ebe8eb512a6298661aba070181edd82e73c1f148f57cec0aa5cf9e453'
CHANGE='联合求解战略维护、分时封锁和机具分段。19 处沿用原实测初值、每期共用六个工时单位、原转移和联合风险限额。改为五期控制加一期无干预预测，五种规划压力每期重新抽取，下一期根据已经观测到的压力选择行动。'
NOTE='实测为图 23 上确认的 25 个通道读数，合并后 19 个位置。15,625 条压力路径是规划情景。计数下界仅用高层动作和每条可控历史的更新上限。封锁和分段全部实核，不计入规模下界。两次封锁之间的列车保护间隔及每班三处为规划条件。'
TEMPLATE={'actions':[],'possessions':[]}
PROBLEM="""
# P0478 · 荷兰 Geo 047 A 线分阶段养护

这是三层联合规划扩展版。TU Delft 报告图 23 给出 71 个 200 米单元的线路几何读数。原筛查按两种方法均确认越线的 25 项读数得到 19 个位置。units 按位置排序，id 为 1 起的单元号，channels 标记确认的纵向及横向通道。con 是其中最大相对严重度，单位为相对于当地参考线的千分数。初始历史 aux 假定为零。图上读数受像素分辨率限制。未确认的单元和通道不当作零测值。上层选动作，中层定封锁，低层给每班实际机具区间。按同一历史同时优化，不能用预计工时替代实际排程，计划未在真实线路预约。

每期结束后观测一个整条线路共用的压力编号 ω∈{0,…,4}。各期独立等概率。位置 j 同期漂移 d=units[j].drift[ω]，同一期所有位置共享 ω。五个压力组合是规划条件，未实测未来退化。六期均有漂移，前五期可干预，第六期只能自然退化。每个周期长度为一个规划期。

## 外层决策

第 t 期开始时对位置 j 选择一个动作 a[t,h,j]∈{0,1,2}，依次为无干预、捣固和完全更新。h 是此前 t−1 次压力的有序前缀，决策时不可见当期或未来压力。相同前缀只能用同一个动作向量。actions 是按 t=1,…,5 串接的二维整数数组，每行按 units 顺序给出 19 个动作。每期按 h 的字典序，从 0 起最右位变化最快，首期仅一行。stage_offsets 为各期起始行号及总行数。

每条可实现路径均须满足以下硬约束。每期 Σ_j work[a_j] ≤ 6，工时单位依次为 0、1、2。每处五期中最多两次捣固，捣固不得相邻。每处五期中最多完全更新一次。完全更新会恢复物理历史，但不会退还计划期内累计动作次数。

## 中层封锁和低层施工

possessions 与 actions 逐行对应，每行是该期零至两次实际封锁的有序数组。无干预时填 []。每班给出 [开始分钟,结束分钟,工种,作业段数组]。端点取整数。沿用 440 分钟时间域与 220 分钟费率边界，新增 [213,227] 列车保护间隔。每个封锁完全落在 [0,213] 或 [227,440]，每窗至多一班，按时间递增，至少相隔 10 分钟。每班时长 T 至少 65 分钟，只做同一种工，工种 1 表示捣固、2 表示完全更新。每班含一至三个登记位置，最多四段。每个登记位置必须恰好按 actions 指定次数和工种执行，无动作的位置不得覆盖。

某工种本期登记位置为 n 个，单元生产分钟 p 分别为 12、24。若 n=0，净封锁需求 E=0。若 1≤n≤3，E=36+(40+p)n。若 n>3，E=36+210+(40+p)(n−3)。该工种全部封锁的 Σ(T−10)≥E。此为原先的预测预留，同时还需满足下列真实几何作业时钟。

以 200 米为单位，位置 id 在 id−0.5，作业段 [l,r] 为整数格端点，0≤l<r≤71，长度 1 到 6。每段至少覆盖一个登记位置，间隔至少 0.5，按里程升序。跨过未登记格也要付生产时间。每段开机与落机各 20 分钟，走行按每格 0.48 分钟计。沿用原作业模型末段走向下一未激活段的时间，未激活段起点固定在里程 72。每班实际用时

$ B=10+Σ_i (40+p(r_i−l_i))+0.48 Σ_i(l_{i+1}−r_i) ≤ T. $

最后一个有效段的后继起点为 72。登记上限三处，故总有未激活段。开工准备 10 分钟计入 B。当天封锁费用 F 为每次固定 18 加实际封锁分钟乘第一窗费率 1 或第二窗费率 2。为合并原三级目标，要求低层完整覆盖所有被选任务，同时计入封锁费、实际占用时间和活跃段数。新增权重用于比较不同战略动作的施工代价。这里解的是三层联合计划，不复现原先逐层增加预计工时的启发式过程。

## 状态、机会条件和费用

以 x=con，m=aux 初始化各处。给定当期动作和随后揭示的 d，按下式更新。所有取整均向下。

* 无干预时 (x′,m′)=(x+d,m)。
* 捣固时 (x′,m′)=(350+⌊x/4⌋+80m+⌊d/4⌋,m+1)。
* 完全更新时 (x′,m′)=(200+⌊d/5⌋,0)。

在全部 5⁶ 条等概率压力路径中，至少 4/5 的路径需要同时满足六次转移后所有位置 x′≤1450。一次违反即整条路径失败，多处或多期违反只计一次。动作约束在风险失败路径上仍须成立。最小化全路径期望总费用，包括发生越限的路径

$ E[Σ_{t=1}^{6} (Σ_j (x'_{tj}/1000 + γ[a_{tj}]/250) + (F_t+Σ_{班}(B+段数))/1000)]. $

γ=[0,375,850] 为规划费用，条件目标为零。第六期无动作费用。
"""
def generate():
    raw=pinned('original.json',OLD)
    readout=pinned('screen.json',SCREEN)
    meta=pinned('source_manifest.json',META)
    fail_if(readout['original']!=meta['source']['sha256'],'figure')
    signals=defaultdict(dict)
    for i,kind,y,a,b in readout['matches']:
        zero={'longitudinal':263,'alignment':623}[kind]
        signals[i][kind]=round(F(1000*(2*zero-a-b),2*(zero-y)))
    units=[]
    for i,p in sorted(signals.items()):
        drift=[max(u if 'longitudinal' in p else 0,v if 'alignment' in p else 0)
               for u,v in ((45,40),(75,65),(95,95),(130,80),(90,145))]
        units.append(dict(id=i,channels=sorted(p),con=max(p.values()),aux=0,drift=drift))
    fail_if(units!=raw['units'] or len(units)!=19,'historical severity')
    source=dict(**meta['source'],publisher='TU Delft',readings=len(readout['matches']),
        sites=len(units),screen_sha256=SCREEN,original_sha256=OLD)
    return dict(problem_id=PID,instance_id=IID,source=source,units=units,
        **{k:raw[k] for k in ('line_length','chainage','work','available','gamma','limit','eta','probabilities','occurrences','spacing','slot_edges','slot_disruption','slot_fixed','slot_setup','slot_min','slot_gap','productive','batch_limit','ramp','off_per_unit','cluster_min','cluster_max','cluster_gap','clusters','forecast_transit')},
        access_windows=[[0,213],[227,440]],inactive_successor=72,control_periods=5,prediction_periods=6,stage_offsets=[0,1,6,31,156,781])
def transition(x,h,z,r):
    if z==0:
        return x+r,h
    if z==1:
        return 350+x//4+80*h+r//4,h+1
    return 200+r//5,0

def net(z,n):
    if n==0:return 0
    p=40+12*z
    return 36+(p*n if n<=3 else 210+p*(n-3))

def layout(d,a,slots,row):
    fail_if(type(slots)!=list or len(slots)>2,f'possessions row {row}')
    seen=[0]*19;available=[0]*3;old=-1;last=-10;cost=0
    for b,slot in enumerate(slots):
        array(slot,4,'slot')
        t,e,z,pieces=slot
        array([t,e,z],3,'clock',0,440)
        fail_if(z not in (1,2),'job type')
        window=0 if e<=213 else 1
        fail_if(e-t<65 or window<=old or t<last+10 or (window==1 and t<227),'access window')
        old=window;last=e
        fail_if(type(pieces)!=list or not 1<=len(pieces)<=4,'piece count')
        active=0;end=None;work=250
        for pair in pieces:
            array(pair,2,'stretch',0,71)
            l,r=pair
            fail_if(not 1<=r-l<=6 or (end is not None and l<=end),'stretch geometry')
            if end is not None:work+=12*(l-end)
            work+=25*(40+12*z*(r-l))
            end=r
            hits=[j for j,u in enumerate(d['units']) if 2*l<=2*u['id']-1<=2*r]
            fail_if(not hits,'empty stretch')
            for j in hits:
                fail_if(seen[j] or a[j]!=z,f'wrong coverage {row}')
                active+=1;seen[j]=z
        fail_if(active>3,'crew batch')
        work+=12*(72-end)
        fail_if(work>25*(e-t),'machine clock')
        cost+=25*(18+(1+window)*(e-t)+len(pieces))+work
        available[z]+=e-t-10
    fail_if(seen!=a,f'uncovered action row {row}')
    for z in (1,2):
        fail_if(available[z]<net(z,a.count(z)),'forecast reserve')
    return cost
def evaluate(d,s):
    A=s['actions']
    U=d['units']
    slots=s['possessions']
    n=len(U)
    off=d['stage_offsets']
    array(A,off[-1],'actions')
    array(slots,off[-1],'possessions')
    for k,a in enumerate(A):
        array(a,n,f'actions row {k}',0,2)
    last=[[0]*n,[0]*n,[0]*n]
    frontier=[([(u['con'],u['aux'])for u in U],True,last)]
    charges=[layout(d,a,slots[row],row)for row,a in enumerate(A)]
    cost=0
    fee=0
    good=0
    for stage in range(6):
        next_nodes=[]
        for k,(state,ok,(prev,tamps,renewals)) in enumerate(frontier):
            if stage<5:
                row=off[stage]+k
                a=A[row]
                fee+=charges[row]*5**(6-stage)
                fail_if(sum(d['work'][z]for z in a)>d['available'],f'crew row {row}')
                fail_if(any(p==z==1 for p,z in zip(prev,a)),f'spacing row {row}')
                counts=[v+int(z==1)for v,z in zip(tamps,a)]
                full=[v+int(z==2)for v,z in zip(renewals,a)]
                fail_if(max(counts)>2,f'tamping count row {row}')
                fail_if(max(full)>1,f'renewal count row {row}')
            else:
                a=[0]*n
            price=4*sum(d['gamma'][z]for z in a)
            for r in range(5):
                nxt=[transition(v,h,a[j],U[j]['drift'][r])for j,(v,h)in enumerate(state)]
                cost+=(sum(v for v,h in nxt)+price)*5**(5-stage)
                safe=ok and all(v<=d['limit']for v,h in nxt)
                if stage==5:
                    good+=int(safe)
                else:
                    next_nodes.append((nxt,safe,(a,counts,full)))
        frontier=next_nodes
    prob=F(good,5**6)
    fail_if(prob<F(d['eta']),f'joint risk {prob}')
    expected=F(cost*25+fee,5**6*25000)
    return dict(variables=(off[-1]-off[2])*n,constraints=5**4*n,objective=round(float(expected),9),
        objective_exact=str(expected),objective_sense='min',decision_unit='categorical strategic action',
        expected_construction=float(F(fee,5**6*25000)),expected_strategic=float(F(cost,5**6*1000)),
        submissions_closures=sum(len(q)for q in slots),submissions_stretches=sum(len(q[3])for r in slots for q in r),
        stages_distinct_actions=[len(set(tuple(a)for a in A[off[t]:off[t+1]]))for t in range(5)],
        total_submitted_actions=n*len(A),strategic_nodes=len(A),simulated_paths=5**6,
        safe_paths=good,probability=str(prob),required_probability=d['eta'],
        counted_actions='stages 3,4,5 only',counted_rows='single renewal per unit per five-period decision history',
        size_certificate='独立证据基线按原始最坏增长优先连续三期各捣固 6 处，第四期捣固余下一处。无更新，失败率加 1/25 仍小于 1/5。每个替换节点用单处更新及相应可行班次。清空任一第 3 至 5 期节点，仅将一处改为更新，其他硬约束保持，最多影响 1/25 的路径。每个第 5 期前缀与一处构成一行。清空该节点及其父节点，二者均仅对该处作完全更新，最多影响 1/125 的路径且恰好违反该行。')

def certificate(d):
    # Separate baseline for the count proof. Construct physical shifts even for
    # interventions used only to witness freedom of the strategic variables.
    U=d['units']
    x=[u['con']for u in U];m=[0]*19
    r=[max(u['drift'])for u in U]
    due=set(range(19))
    rows=[];slots=[]
    for t in range(5):
        ids=sorted(due,key=lambda j:(-x[j]-r[j],j))[:6]
        due-=set(ids)
        ids.sort()
        selected=[int(j in ids)for j in range(19)]
        # Alternate positions between shifts to separate adjacent grid cells.
        ss=[]
        for q,list_j in enumerate((ids[::2],ids[1::2])):
            if list_j:
                pairs=[]
                for j in list_j:
                    h=U[j]['id']
                    if pairs and pairs[-1][1]==h-1:pairs[-1][1]=h
                    else:pairs.append([h-1,h])
                ss.append([227*q,213+227*q,1,pairs])
        rows += [selected]*5**t;slots += [ss]*5**t
        x,m=zip(*(transition(x[j],m[j],selected[j],r[j])for j in range(19)))
    for j,u in enumerate(U):
        h=u['id']
        layout(d,[2*int(j==k)for k in range(19)],[[0,150,2,[[h-1,h]]]],0)
    result=evaluate(d,dict(actions=rows,possessions=slots))
    fail_if(F(result['probability'])<F(4,5)+F(1,25),'count proof')
    return rows,slots
def negative(d,s,reject):
    rows,slots=certificate(d)
    reject('omitted_branch',lambda a:a['actions'].pop(),'length')
    reject('boolean',lambda a:a['actions'][0].__setitem__(0,True),'integer domain')
    reject('invalid_task',lambda a:a['actions'][0].__setitem__(0,3),'integer domain')
    reject('all_idle',lambda a:a.update(actions=[[0]*19 for _ in rows],possessions=[[]for _ in rows]),'joint risk')
    def only(a,js,z=1):
        a.update(actions=[[0]*19 for _ in rows],possessions=[[]for _ in rows])
        for j in js:
            a['actions'][j][0]=z
            a['possessions'][j]=[[0,150,z,[[0,1]]]]
    reject('consecutive',lambda a:only(a,(0,1)),'spacing')
    reject('renewal_twice',lambda a:only(a,(31,156),2),'renewal count')
    reject('third_tamping',lambda a:only(a,(0,6,156)),'tamping count')
    def invalid(a,S):
        only(a,[0]);a['possessions'][0]=S
    reject('missing_coverage',lambda a:invalid(a,[]),'uncovered')
    reject('wrong_work',lambda a:invalid(a,[[0,200,2,[[0,1]]]]),'wrong coverage')
    reject('protection_interval',lambda a:invalid(a,[[0,220,1,[[0,1]]]]),'access')
    reject('insufficient_time',lambda a:invalid(a,[[0,70,1,[[0,1]]]]),'machine clock')
    reject('insufficient_plan',lambda a:invalid(a,[[0,97,1,[[0,1]]]]),'forecast reserve')
    reject('duplicated_stretch',lambda a:invalid(a,[[0,200,1,[[0,1],[0,1]]]]),'geometry')
    reject('oversize_piece',lambda a:invalid(a,[[0,200,1,[[0,7]]]]),'geometry')

if __name__=='__main__':
    try:
        run()
    except (ValueError, OSError, TypeError, OverflowError, RecursionError) as e:
        print(json.dumps(dict(feasible=False,error=str(e)),ensure_ascii=False))
        sys.exit(1)

"""Original-domain verifier. This file is self-contained for the registered instance."""
from pathlib import Path
import json,math,hashlib
from decimal import Decimal
from fractions import Fraction as F
def require(c, reason):
    if not c:raise ValueError(reason)
def real(v):
    require(type(v) in (int,float,Decimal,str,F),'expected a finite decimal or rational')
    return F(str(v))
def binary(v):
    require(type(v) is int and v in (0,1),'binary domain')
    return v
def check(pid,instance,solution,scratch):
    if not __debug__:return {'passed':None,'category':'check_error','reason':'Python assertions disabled'}
    try:
        instance=Path(instance);solution=Path(solution)
        require(pid=='P0450','wrong model')
        data=instance.read_bytes()
        require(hashlib.sha256(data).hexdigest()=='61f70010fc70ca9add299c301718b54c5fcfa49157f702fca9f42a1b6b2edc30','registered instance digest')
        obj=json.loads(data,parse_float=Decimal)
        pkt=json.loads(solution.read_bytes(),parse_float=Decimal)
        require(pkt.get('problem_id',pid)==pid and pkt.get('instance_id','bts_alaska_banks_20261208')=='bts_alaska_banks_20261208','instance binding')
        if 'instance_sha256' in pkt:require(pkt['instance_sha256']=='61f70010fc70ca9add299c301718b54c5fcfa49157f702fca9f42a1b6b2edc30','wrong candidate input')
        value,detail=evaluate(obj,pkt['decisions'],instance.parent,solution.parent)
        cost=float(value)
        require(math.isfinite(cost),'objective not finite')
        return dict(passed=True,category='verified',value=cost,score_text=str(value),details=detail,optimality_checked=False)
    except FileNotFoundError as e:return dict(passed=None,category='missing_artifact',reason=str(e)[:240])
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError,OverflowError,StopIteration) as e:
        return dict(passed=False,category='invalid_candidate',reason=str(e)[:300] or 'constraint violation')

from collections import Counter,defaultdict
from bisect import bisect_right
import csv
def number(v):
    if type(v)is list:
        require(len(v)==2 and all(type(q)is int for q in v) and v[1]>0,'rational encoding')
        return F(*v)
    return real(v)
def evaluate(a,s,images,folder):
    T=a['periods'];cap={l['id']:l['capacity'] for l in a['legs']}
    require(len(cap)==len(a['legs']) and min(cap.values())>=1 and T==s.get('periods',T),'dimension')
    f=images/'fares.csv'
    if hashlib.sha256(f.read_bytes()).hexdigest()!='068889cc445a34ad5a0d76cfd838d57305cffe36a1f1e4cf65912189355de472':raise FileNotFoundError('registered fares required')
    hist=defaultdict(Counter);cells=Counter()
    with f.open(encoding='utf-8-sig') as fp:
        for row in csv.DictReader(fp):
            r=row['airport_path'];hist[r][int(row['market_fare_cents'])]+=int(row['survey_passengers']);cells[r]+=1
    require(cells==a['price_class_cells'],'route classes')
    prefix={}
    for r,ct in hist.items():
        levels=sorted(ct);ws=[0];rs=[0]
        for fare in levels:
            ws.append(ws[-1]+ct[fare]);rs.append(rs[-1]+ct[fare]*fare)
        prefix[r]=levels,ws,rs
    paths=a['paths'];weights={}
    single={};children=defaultdict(list);parent={};expected=0;numprod=0
    for g,rec in paths.items():
        edges=rec['legs'];r=rec['route'];base=':'.join(r.split(':')[:2])
        weights[g]=F(10,a['quarter_departures'][base])*number(a['request_weights'][g])/T
        require(weights[g]>=0 and set(edges)<=set(cap),'path input')
        expected+=weights[g]*prefix[r][1][-1]
        numprod+=cells[r]
        if len(edges)==1:
            require(edges[0] not in single,'single leg')
            single[edges[0]]=g
        else:
            i,j=edges
            require(i not in parent and i!=j,'feeder topology')
            parent[i]=j;children[j].append((i,g))
    require(set(single)==set(cap) and not set(parent).intersection(children),'disjoint star topology')
    require(expected==number(a['arrival_probability']) and T*expected==number(a['expected_requests']) and 0<=expected<=1,'arrival calibration')
    centers=set(cap)-set(parent)
    def separate(cur,nxt):
        # A declined request is lost, so the mass of each offered class is
        # fixed. Conditional on seat availability, offer all positive margins.
        gain={}
        for g,rec in paths.items():
            z=sum(nxt[i] for i in rec['legs'])
            levels,w,r=prefix[rec['route']]
            j=bisect_right(levels,z)
            gain[g]=weights[g]*(r[-1]-r[j]-z*(w[-1]-w[j]))
        def local(i):
            # x_i=0 if unavailable; otherwise maximize over [1,c_i].
            p=nxt[i]-cur[i]
            return gain[single[i]]+max(p,p*cap[i])
        worst=0
        for c in centers:
            no=0;yes=local(c)
            for leaf,g in children[c]:
                leaf_gain=local(leaf)
                no+=max(0,leaf_gain)
                yes+=max(0,leaf_gain+gain[g])
            worst+=max(no,yes)
        return worst
    if 'runs' in s:
        require(set(s)<={'periods','runs'},'terminal state is fixed; do not mix encodings')
        runs=s['runs']
    else:
        # Earlier primal shorthand with an optional separate dual witness.
        require(set(s)<={'periods','leg_prices_cents','theta_per_remaining_period_cents','allocated_expected_requests'},'legacy format')
        require(set(s['leg_prices_cents'])==set(cap),'legacy dimensions')
        runs=[dict(length=T,V=s['leg_prices_cents'],delta=s['theta_per_remaining_period_cents'])]
    cur=dict.fromkeys(cap,0);theta=0;first=None;end=0;last_delta=None;checked=0;minimum=None
    def ensure(margin,period):
        nonlocal checked,minimum
        require(margin>=0,'violated D1 (7), period '+str(period))
        checked+=1
        if minimum is None or margin<minimum:minimum=margin
    for run in runs:
        require(set(run)=={'length','V','delta'} and type(run['length'])is int and run['length']>=1,'positive run')
        require(set(run['V'])<=set(cap),'flight ID')
        nxt=cur.copy()
        nxt.update({k:number(v) for k,v in run['V'].items()})
        inc=number(run['delta'])
        if first is None:first=nxt
        else:ensure(last_delta-separate(cur,nxt),end)
        if run['length']>=2:ensure(inc-separate(nxt,nxt),end+1)
        cur=nxt;last_delta=inc;end+=run['length'];theta+=inc*run['length']
    require(end==T,'period coverage')
    ensure(last_delta-separate(cur,dict.fromkeys(cap,0)),T)
    value=theta+sum(first[k]*c for k,c in cap.items())
    return value,dict(legs=len(cap),products=numprod,paths=len(paths),periods=T,distinct_transition_tests=checked,decision_coefficients=(1+len(cap))*T,min_slack=str(minimum),dual_checked=False)

from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0441-real-contract-network-v2'
ANSWER=PROJECT/'solutions'/'real'/'P0441-real-contract-network-v2'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0441'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import datetime, subprocess, collections
from decimal import Decimal as D
ROOT=HERE
from fractions import Fraction as F

from functools import lru_cache

@lru_cache(maxsize=32000)
def sales_curve(local, pooled, w):
    m = sum((n for _, n in pooled))
    h = sum((n for _, n in local))
    dmax = max((d for d, _ in pooled))
    cnt = [0] * (dmax + 1)
    for d, n in pooled:
        cnt[d] += n * w
    for d, n in local:
        cnt[d] += n * m
    den = (h + w) * m
    val = [0]
    tail = den
    for n in cnt[:-1]:
        tail -= n
        val.append(val[-1] + tail)
    return (den, val)

def response(row, prior, w, net, all_lines=False):
    curves = []
    for p in sorted(prior, key=int):
        den, vals = sales_curve(tuple(map(tuple, row['hist'][p])), tuple(map(tuple, prior[p])), w)
        curves.append((int(p), den, vals))
    dmax = max((len(z[2]) - 1 for z in curves))
    best = (F(0), -curves[0][0], 0)
    picked = (F(0), F(curves[0][0]), 0)
    lines = [picked]
    for q in range(1, dmax + 1):
        rn, rd, pn, pp, sn, sd = (0, 1, curves[0][0], 1, 0, 1)
        pl = None
        for price, den, vals in curves:
            y = vals[min(q, len(vals) - 1)]
            if pl is not None:
                A = price * yl * den - pl * y * dl
                B = yl * den - y * dl
                if B > 0 and 2 * pl * B < A < 2 * price * B:
                    diag = 2 * (price - pl) * den * dl
                    if A * A * rd > rn * 2 * B * diag:
                        rn, rd, pn, pp, sn, sd = (A * A, 2 * B * diag, A, 2 * B, A, diag)
            if y * price * rd > rn * den:
                rn, rd, pn, pp, sn, sd = (y * price, den, price, 1, y, den)
            pl, dl, yl = (price, den, y)
        if all_lines:
            lines.append((F(sn, sd), F(pn, pp), q))
        state = (F(rn, rd) - net * q, -F(pn, pp), -q)
        if state > best:
            best, picked = (state, (F(sn, sd), F(pn, pp), q))
    return lines if all_lines else picked

def best(lines,net):
    return max(lines,key=lambda z:(z[0]*z[1]-net*z[2],-z[1],-z[2]))

def canon(x):return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False).encode()

def h(x):return hashlib.sha256(canon(x)).hexdigest()

def bind(model,d,expected):
 assert set(d)=={'pid','instance_hash','decisions'} and d['pid']==model['pid']
 assert d['instance_hash']==expected
 assert type(d['decisions'])is list and len(d['decisions'])==len(model['members'])
 seen=set()
 for a,b in zip(model['members'],d['decisions'],strict=True):
  assert set(b)=={'id','fields_hash','decision'} and a['id']==b['id'] and a['fields_hash']==b['fields_hash']
  assert b['id']not in seen
  seen.add(b['id'])

def scalar(n, m, b, z, law=None):
    if n == 441:
        r = F(z)
        c = F(b['c'])
        assert 0 <= r <= c
        sales, price, q = m.response(b, b['prior'], int(F(b['W'])), c - r)
        assert r * q <= F(b['budget'])
        return [str(price), str(q), str(sales)]
    raise ValueError(n)
def replay(x,d):
    submission=dict(pid=PID,instance_hash=h(x),decisions=d)
    bind(x,submission,h(x))
    model=sys.modules[__name__]
    laws=[None]*len(d)
    values=[scalar(441,model,a['fields'],b['decision'],law) for a,b,law in zip(x['members'],d,laws,strict=True)]
    return dict(value=None,comparison='componentwise',row_count=len(values),outputs=values)
if __name__=='__main__':
    x=rd(INPUT)
    d=rd(RESULT)['decisions']

    print(json.dumps(replay(x,d),default=str,allow_nan=False))

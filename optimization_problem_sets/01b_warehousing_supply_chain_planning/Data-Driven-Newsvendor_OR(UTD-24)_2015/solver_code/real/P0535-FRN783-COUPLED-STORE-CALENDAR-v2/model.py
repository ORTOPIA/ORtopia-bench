from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0535-FRN783-COUPLED-STORE-CALENDAR-v2'
ANSWER=PROJECT/'solutions'/'real'/'P0535-FRN783-COUPLED-STORE-CALENDAR-v2'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0535'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import datetime, subprocess, collections
from decimal import Decimal as D
ROOT=HERE
import datetime,collections,hashlib,json,math,os,random

from fractions import Fraction as F

from pathlib import Path

def hidden(x):
    buf=(HERE/'holdout.json').read_bytes()
    assert hashlib.sha256(buf).hexdigest()==x['holdout_sha256']
    return json.loads(buf)

def laws_for_evaluation(x):
    hold=hidden(x);days={d:datetime.date.fromisoformat(d).toordinal()for group in hold.values()for d,_ in group}
    scale=x['ticks_per_unit']
    for index,(store,date,weekday)in enumerate(x['schedule']):
        assert datetime.date.fromisoformat(date).weekday()==weekday
        freq=collections.Counter()
        # Assessment-only population. No counts are used in the order calculation.
        for other,demand in hold[str(store)]:
            dist=abs(days[other]-days[date])
            w=(1+2*int(dist%7==0))*(100-dist)
            assert w>0 and demand>=0
            freq[demand]+=w
        yield index,freq


def blind(rows):
 # The child receives no sample key, store, dates, holdout, seed or other columns.
 program="""import json,sys
from fractions import Fraction
def submit(s):
 assert set(s)=={'sample','scale','b','h'}
 y=sorted(s['sample']);b=s['b'];a=s['h']
 return str(Fraction(y[(len(y)*b-1)//(a+b)],s['scale']))
for line in sys.stdin:print(submit(json.loads(line)))
"""
 answer=subprocess.check_output([sys.executable,'-I','-S','-B','-c',program],input=b'\n'.join(canon(d['fields'])for d in rows),cwd=ROOT).decode().splitlines()
 assert len(answer)==len(rows)
 return answer,hashlib.sha256(program.encode()).hexdigest()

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
    if n == 535:
        u = F(str(z))
        assert u >= 0
        return str(sum((v * (b['b'] * max(F(d, b['scale']) - u, 0) + b['h'] * max(u - F(d, b['scale']), 0)) for d, v in law.items())) / sum(law.values()))
    raise ValueError(n)
def replay(x,d):
    submission=dict(pid=PID,instance_hash=h(x),decisions=d)
    bind(x,submission,h(x))
    model=sys.modules[__name__]
    laws=(v for _,v in laws_for_evaluation(rd(HERE/'assessment.json')))
    values=[scalar(535,model,a['fields'],b['decision'],law) for a,b,law in zip(x['members'],d,laws,strict=True)]
    return dict(value=None,comparison='componentwise',row_count=len(values),outputs=values)
if __name__=='__main__':
    x=rd(INPUT)
    d=rd(RESULT)['decisions']
    assert blind(x['members'])[0]==[r['decision']for r in d]
    print(json.dumps(replay(x,d),default=str,allow_nan=False))

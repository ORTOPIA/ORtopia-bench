"""Kernel-timed search over two-stage feedback prices for two finite-stock continuous-time papers."""
from fractions import Fraction as F
import hashlib
import json
import math
import os
from pathlib import Path
import random
import shutil
import signal
import socket
import sys
import time
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import io
import numpy as np
from core import save,sha
import stockprice_bounds as m




def npz(path,arrays):
    tmp=path.with_suffix('.pending')
    with ZipFile(tmp,'w') as z:
        for name,a in arrays.items():
            b=io.BytesIO();np.lib.format.write_array(b,np.asarray(a),version=(1,0),allow_pickle=False)
            info=ZipInfo(name+'.npy',(1980,1,1,0,0,0));info.create_system=0;info.external_attr=0o600<<16;info.compress_type=ZIP_DEFLATED
            z.writestr(info,b.getvalue())
    os.replace(tmp,path)




def outward(q,s):
    x=float(q)
    if (F(x)-q)*s<0:return math.nextafter(x,math.inf if s>0 else -math.inf)
    return x


def search(out,d,seconds):
    start=time.monotonic_ns();signal.signal(signal.SIGALRM,signal.SIG_DFL);signal.setitimer(signal.ITIMER_REAL,seconds)
    q=d['inventory'];total=d['horizon']*d['arrival_rate'];upper,dual=m.upper(d);center=m.demand_tick(d,F(q,total))
    save(out/'price-upper.json',dict(bound=str(upper),certificate=dual))
    contacts=sorted(set(max(1,t) for t in dual['contact_ticks']+[center]));rng=random.Random(10466)
    best=None;rounds=0;bestfirst=center;bestfraction=5000
    while True:
        if rounds==0:split=5000;tick=center;radius=6
        elif rounds in (1,2) and len(dual['contact_ticks'])==2:
            lower_tick,higher_tick=dual['contact_ticks']
            first,second=(lower_tick,higher_tick) if rounds==1 else (higher_tick,lower_tick)
            first_rate,second_rate=m.rate(d,first),m.rate(d,second)
            tick=first;radius=7
            split=max(100,min(9900,round(10000*(F(q,total)-second_rate)/(first_rate-second_rate))))
        else:
            split=max(100,min(9900,(rng.randrange(500,9000) if rounds%5==0 else bestfraction+rng.randint(-900,900))))
            near=max(1,round(m.TICKS/math.sqrt(q)))
            if rounds%4==0:tick=rng.choice(contacts)
            elif rounds%7==0:tick=(rng.choice(contacts)+rng.choice(contacts))//2
            else:tick=bestfirst+rng.randint(-3*near,3*near)
            tick=max(1,min(m.TICKS,tick));radius=min(16,6+rounds//4)
        frac=F(split,10000);resid=(q-total*frac*m.rate(d,tick))/(total*(1-frac))
        target=max(1,m.demand_tick(d,resid));span=max(4,round(m.TICKS*math.sqrt(float(q*frac)+1)/(total*float(1-frac))))
        length=min(17,4+rounds//3)
        alternatives=sorted(set(max(1,min(m.TICKS,int(x))) for x in [*contacts,target,*(target+k*span//4 for k in range(-length,length+1))]))
        lower,act,info=m.evaluate(d,frac,tick,alternatives,radius)
        if lower>upper:raise ValueError('Revenue endpoints crossed')
        if best is None or lower>best:
            best=lower;bestfirst=tick;bestfraction=split
            npz(out/'solution.npz',dict(first_tick=np.array([tick],'i4'),split=np.array([frac.numerator,frac.denominator],'i4'),
                alternatives=np.array(alternatives,'i4'),decision=np.array(act,'i2'),observed_min=np.array([info['observed_first_min']],'i4'),
                radius=np.array([radius],'i2')))
        rounds+=1;progress=dict(rounds=rounds,offered_prices=len(alternatives),candidate_lower=str(lower),best_lower=str(best),upper=str(upper),current_split=str(frac),**info)


"""Main-container kernel-timed search over feasible infinite schedules and exact Bellman upper certificates."""
from fractions import Fraction as F
import hashlib,json,math,os,random,shutil,signal,socket,sys,time
from pathlib import Path
import numpy as np
from core import save,sha
from stockprice_run import npz,outward
import reference499 as m

KEYS=('upper_price','initial_reference','demand_intercept','base_slope','gain_slope','loss_slope','memory','discount')




def search(out,d,sec):
    t=time.monotonic_ns();signal.signal(signal.SIGALRM,signal.SIG_DFL);signal.setitimer(signal.ITIMER_REAL,sec)
    rng=random.Random(499);bestp=[];bestc=[];bestw=[];lo=None;hi=None;rounds=0;sw=[0]*4
    while True:
        if rounds:
            if rounds in (2,5,9,14,22,37):sw=np.repeat(sw,2).tolist()
            sw=m.iterate(d,sw,steps=4+rounds%10)
        current_hi,_=m.upper(d,sw);path=m.trajectory(d,sw,40);schedule=[]
        if rounds==0:schedule.append(([],[m.UNIT//2]))
        for k in (1,2,3,4,5,7,8,10):
            schedule.extend([([],path[-k:]),(path[:6],path[-k:]),(path[:18],path[-k:])])
        if bestc:
            for _ in range(7):
                cut=list(bestc);i=rng.randrange(len(cut));cut[i]=max(0,min(m.UNIT,cut[i]+rng.randint(-240,240)))
                schedule.append((bestp,cut))
        updated=False
        if not bestw or current_hi<hi:hi=current_hi;bestw=list(sw);updated=True
        for prefix,cycle in schedule:
            v=m.lower(d,cycle,prefix)
            if lo is None or v>lo:lo=v;bestp=list(prefix);bestc=list(cycle);updated=True
        if lo>hi:raise ValueError('Inconsistent infinite-horizon bounds')
        if updated:
            npz(out/'solution.npz',dict(slopes=np.asarray(bestw,'i8'),cycle=np.asarray(bestc,'i4'),prefix=np.asarray(bestp,'i4')))
        rounds+=1;progress=dict(rounds=rounds,price_candidates_verified=len(schedule),potential_intervals=len(sw),
                                 best_lower=str(lo),best_upper=str(hi),best_period=len(bestc),best_transient=len(bestp))


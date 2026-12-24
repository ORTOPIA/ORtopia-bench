"""Kernel-timed stationary feedback-policy and continuous verification-function search."""
from pathlib import Path
import json,math,os,random,shutil,signal,socket,sys,time
import numpy as np
from core import save,sha
from stockprice_run import npz,outward
import workload485_market as m
from workload485_witness import coefficients
from workload485_hjb import bounds,suggest

def checkpoint(out,dual,primal):
    npz(out/'solution.npz',dict(dual_knots=dual[0],dual_controls=dual[1],primal_knots=primal[0],primal_controls=primal[1]))

def search(out,d,seconds):
    start=time.monotonic_ns();signal.signal(signal.SIGALRM,signal.SIG_DFL);signal.setitimer(signal.ITIMER_REAL,seconds)
    model=m.Market(d,m.arrays(out));npz(out/'workload-market-proof.npz',model.solve());del model
    co,_=coefficients(out,d);rng=random.Random(485);bestlo=besthi=None;count=0;dual_changes=primal_changes=0;last=0;level=3
    while True:
        # Improve the Riccati mesh as well as upper and lower comparison functions
        # separately. On a fixed mesh, perturb the distribution of derivative knots.
        mesh=min(196608,(1<<min(level,18)))
        step=count%4
        if step==0:offset=(0.,0.)
        else:
            amp=(0.20/mesh + 0.00035)*(.2 if step==1 else 1.0)
            offset=(rng.uniform(-amp,amp),rng.uniform(-amp,amp))
        if count>=68:mesh=rng.randrange(56000,196609)
        x,u=suggest(co,d['drift_limit'],mesh,offset);low,high=bounds(co,d['drift_limit'],x,u)
        edit=False
        if bestlo is None or low>bestlo:bestlo=low;dual=(x,u);dual_changes+=1;edit=True
        if besthi is None or high<besthi:besthi=high;primal=(x,u);primal_changes+=1;edit=True
        if edit:checkpoint(out,dual,primal)
        count+=1
        if count%4==0:level+=1
        now=time.monotonic_ns()
        if edit or now-last>=4*10**9:
            row=dict(candidates=count,mesh=mesh,lower_improvements=dual_changes,upper_improvements=primal_changes,
                exact_lower=str(bestlo),exact_upper=str(besthi),search_clock_ns=now)
            last=now

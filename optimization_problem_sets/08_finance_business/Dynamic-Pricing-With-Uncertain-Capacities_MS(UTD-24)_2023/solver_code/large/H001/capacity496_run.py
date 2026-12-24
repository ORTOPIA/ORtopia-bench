"""Actively refine equilibrium profits, public posterior disaggregation and informative price-strategy bounds."""
from fractions import Fraction as F
from pathlib import Path
import json,os,random,shutil,signal,socket,sys,time
import numpy as np
from core import save,sha
from stockprice_run import npz,outward
from capacity496_math import Signal
from capacity496_search import probability
from capacity496_strategy import curve
def checkpoint(root,p):
    npz(root/'solution.npz',dict(posterior_calculation=np.array(p,'<i4')))
def search(out,d,seconds):
    begin=time.monotonic_ns();signal.signal(signal.SIGALRM,signal.SIG_DFL);signal.setitimer(signal.ITIMER_REAL,seconds)
    model=Signal(out,d);alpha=F(d['capacity_prior']);joint=1-(1-alpha)**2
    bins=4;bits=40;step=0;last=0;tick=3375;grid=8;parts=6
    while True:
        ll,lh=probability(model,alpha,bins,bits);_,h=probability(model,joint,bins,bits)
        low=alpha+(1-alpha)*ll/2;upper=(1+joint+(1-joint)*h)/2;assert low<upper
        # Retain an informative, strictly interior family member. Increase numerical
        # accuracy for its endogenous support, mixing mass and type-contingent values.
        evidence=curve(model,alpha,F(tick,4096),grid,parts)
        checkpoint(out,(bins,bits,tick,grid,parts))
        now=time.monotonic_ns()
        row=dict(posterior_signal_groups=bins,precision_bits=bits,semiseparating_price_interval=evidence['posterior_first_price'],sampled_market_indices=step+1,
                 signal_aggregation_error=str(lh-ll),exact_lower=str(low),exact_upper=str(upper),search_clock_ns=now)
        if bins<model.n:bins=min(2*bins,model.n)
        else:bits=min(8192,bits+8)
        step+=1;tick=3100+(step*151)%860;grid=min(80,8+step//2);parts=min(72,6+step//2)

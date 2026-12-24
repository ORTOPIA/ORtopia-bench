"""Kernel-timed coupled search of nonlinear incentive menus and rigorous full-model upper certificates."""
from pathlib import Path
from fractions import Fraction as F
import heapq,json,os,random,shutil,signal,socket,sys,time
import numpy as np
from core import save,sha
from stockprice_run import npz,outward
from menu472_math import Technology,contract,global_cell,DUAL

def checkpoint(root,p,bits,heap):
    knots=sorted([a for _,a,_ in heap]+[DUAL])
    npz(root/'solution.npz',dict(contract_ticks=np.array(p,'<i4'),root_accuracy_bits=np.array([bits],'<i4'),global_precision_partition=np.array(knots,'<i8')))

def search(out,d,seconds):
    begin=time.monotonic_ns();signal.signal(signal.SIGALRM,signal.SIG_DFL);signal.setitimer(signal.ITIMER_REAL,seconds)
    tech=Technology(out,d);rng=random.Random(472);best=None;prev=None;bp=[58000,6000,9000];bb=26;seq=improv=0;last=0
    heap=[(global_cell(d,tech,0,DUAL),0,DUAL)]
    while True:
        bits=min(43,20+seq//50)
        if seq==0 or seq%25==0:p=bp.copy()
        elif seq%13==0:p=[rng.randrange(10000,99000),rng.randrange(100,31000),rng.randrange(50,42000)]
        else:
            step=rng.choice((1,3,10,35,140,650,2400,7500))
            p=[max(1,min(120000,v+rng.randint(-step,step))) for v in bp]
        p[1]=min(p[0],p[1])
        low,info=contract(d,tech,p,bits);change=(best is None or low>best)
        if change:best=low;bp=p;bb=bits;improv+=1
        if len(heap)<150000:
            for j in range(3):
                v,a,b=heapq.heappop(heap);mid=(a+b)//2
                if a==mid:heapq.heappush(heap,(v,a,b));break
                heapq.heappush(heap,(global_cell(d,tech,a,mid),a,mid));heapq.heappush(heap,(global_cell(d,tech,mid,b),mid,b))
        upper=F(d['mean'])+F(1,2)-heap[0][0];assert best<=upper
        now=time.monotonic_ns()
        if seq==0 or change or now-last>=6*10**9:
            checkpoint(out,bp,bb,heap)
            row=dict(contracts_evaluated=seq+1,feasible_improvements=improv,dual_partition_cells=len(heap),search_clock_ns=now,exact_lower=str(best),exact_upper=str(upper))
            last=now
        seq+=1

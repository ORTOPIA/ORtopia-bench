"""Cold kernel-timed full-system optimization with separate all-state paper-approximation evidence."""
from fractions import Fraction as Q
import json,math,os,shutil,signal,socket,sys,time
from pathlib import Path
import numpy as np
from core import save,sha
from stockprice_run import npz,outward
from inventory492 import solve
from inventory492_verify import check_all
from inventory492_full import System,encode,decode
from inventory492_full_verify import verify



def checkpoint(folder,lo,hi,policy,S):
    npz(folder/'solution.npz',encode(lo,hi,policy,S))


def search(folder,d,seconds):
    tic=time.monotonic_ns();signal.signal(signal.SIGALRM,signal.SIG_DFL);signal.setitimer(signal.ITIMER_REAL,seconds)
    system=System(d);S=1<<30;low=np.full(system.N,-system.limit*S,'i8');high=-low;policy=system.ids
    checkpoint(folder,low,high,policy,S)
    approx=solve(d);checked=check_all(d,approx)
    npz(folder/'irp-approx-policy.npz',{str(j):v['policy'] for j,v in enumerate(approx)})
    save(folder/'irp-approx-customers.json',dict(rounds=[{k:z for k,z in v.items() if k!='policy'} for v in approx],independent_exact_check=checked))
    del approx
    it=0
    while True:
        it+=1;prev=int(high[system.start])-int(low[system.start]);low,high,policy=system.update(low,high,S)
        width=int(high[system.start])-int(low[system.start])
        if it%7==0 or it==1:checkpoint(folder,low,high,policy,S)
        unclear=None
        if width*16<=S and it%5==0:
            unclear=system.global_policy(low,high,policy,S)
            if unclear==0:
                check=verify(d,low,high,policy,S)
                if not check['proved_global_optimal_policy']:raise ValueError('Independent full-system optimality proof failed')
                checkpoint(folder,low,high,policy,S)
                save(folder/'irp-global-optimality.json',check)
                signal.setitimer(signal.ITIMER_REAL,0);return
        if it%11==0 and prev==width and width<=32:
            # Enter higher precision while the rigorous interval straddles
            # action ties. Convert to Python integers before a widening shift.
            low=low.astype(object)*256;high=high.astype(object)*256;S*=256


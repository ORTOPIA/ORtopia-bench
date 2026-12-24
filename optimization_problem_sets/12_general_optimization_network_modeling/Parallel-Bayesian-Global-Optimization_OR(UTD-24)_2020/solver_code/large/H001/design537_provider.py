"""Separate noiseless scalar oracle for the frozen realization. No acquisition code is imported."""
import json,os,time
from pathlib import Path
import numpy as np
import design537 as m




def value(d,a,theta,x):
    if not m.design_ok(d,x):raise ValueError('Oracle received an infeasible query')
    f=m.features(x);return m.public_value(a,f)+int(np.sum(theta.astype('i4')*f,dtype='i8'))


def search_cpu_ns(pid):
    """Read only the search process CPU clock, even while it waits for the oracle."""
    import ctypes,errno
    lib=ctypes.CDLL(None)
    cpu_id=ctypes.c_int()
    rc=lib.clock_getcpuclockid(pid,ctypes.byref(cpu_id))
    if rc==errno.ESRCH:return None
    if rc:raise OSError(rc,os.strerror(rc))
    try:return time.clock_gettime_ns(cpu_id.value)
    except OSError as exc:
        # The timer may have killed the child between lookup and reading.
        if exc.errno in (errno.ESRCH,errno.EINVAL):return None
        raise


def serve(out,pipe,d,a):
    import hashlib
    with np.load(out/'design-oracle.npz') as f:theta=f['residual']
    baseline=m.baseline(d,a);best=baseline;best_val=None;best_id=-1;seen=set();rounds=0
    active=os.environ.get('ORTOPIA_ACTIVE_CLOCK')=='1'
    while True:
        try:records=pipe.recv()
        except (EOFError,ConnectionResetError):return
        if not isinstance(records,list) or len(records)!=d['batch'] or (rounds+1)*len(records)>d['query_budget']:raise ValueError('Batch limit')
        xc=[];values=[];keys=[];sent=time.monotonic_ns()
        if active:
            clock=json.loads((out/'algorithm-clock.json').read_bytes())
            sent_cpu=search_cpu_ns(clock['child_pid'])
            if sent_cpu is None or sent_cpu>=clock['cpu_deadline_ns']:return
        for j,entry in enumerate(records):
            if entry['parent']!=-1 and entry['parent']!=best_id:raise ValueError('Noncausal parent')
            start=baseline if entry['parent']==-1 else best
            x=m.mutate(start,entry['edit']) if entry['edit'] is not None else start.copy()
            key=hashlib.sha256(x.tobytes()).hexdigest()
            if key in seen or key in keys:raise ValueError('Duplicate design')
            keys.append(key);values.append(value(d,a,theta,x));xc.append(x)
        now=time.monotonic_ns()
        if active:
            done_cpu=search_cpu_ns(clock['child_pid'])
            if done_cpu is None or done_cpu>clock['cpu_deadline_ns']:return
        else:
            clock=json.loads((out/'algorithm-clock.json').read_bytes())
            if now>clock['start_ns']+clock['seconds']*10**9:return
        row=dict(round=rounds,dispatched_ns=sent,completed_ns=now,batch=records,design_sha256=keys,scalar_numerators=values)
        if active:row.update(dispatched_cpu_ns=sent_cpu,completed_cpu_ns=done_cpu)
        with (out/'design-queries.jsonl').open('a') as f:f.write(json.dumps(row,separators=(',',':'))+'\n')
        seen.update(keys)
        for j,x in enumerate(xc):
            if best_val is None or values[j]<best_val:best=xc[j];best_val=values[j];best_id=rounds*d['batch']+j
        rounds+=1
        try:pipe.send(values)
        except (BrokenPipeError,ConnectionResetError):return

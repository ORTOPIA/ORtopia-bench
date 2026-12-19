"""Available process-tree and host commit allowance for Gurobi's soft memory limit."""
import os


def proposed_limit(current_gb,job_fraction=.70):
    fraction=.70
    try:
        import psutil
    except ImportError:
        return None
    available=psutil.virtual_memory().available
    if os.name=='nt':
        import ctypes as c
        from ctypes import wintypes as w
        class Memory(c.Structure):
            _fields_=[('length',w.DWORD),('load',w.DWORD)]+[(key,c.c_ulonglong) for key in
                       ('physical','free_physical','commit','free_commit','virtual','free_virtual','extended')]
        class Basic(c.Structure):
            _fields_=[('ptime',c.c_longlong),('jtime',c.c_longlong),('flags',w.DWORD),('min_ws',c.c_size_t),('max_ws',c.c_size_t),
                      ('processes',w.DWORD),('affinity',c.c_size_t),('priority',w.DWORD),('scheduling',w.DWORD)]
        class Limits(c.Structure):
            _fields_=[('basic',Basic),('io',c.c_ulonglong*6),('process_limit',c.c_size_t),('job_limit',c.c_size_t),
                      ('process_peak',c.c_size_t),('job_peak',c.c_size_t)]
        memory=Memory();memory.length=c.sizeof(memory)
        if c.windll.kernel32.GlobalMemoryStatusEx(c.byref(memory)):
            available=min(available,memory.free_commit)
        limits=Limits()
        if c.windll.kernel32.QueryInformationJobObject(None,9,c.byref(limits),c.sizeof(limits),None):
            if limits.basic.flags&0x200:
                fraction=job_fraction
                class JobUsage(c.Structure):
                    _fields_=[('current',c.c_ulonglong),('peak',c.c_ulonglong)]
                usage=JobUsage()
                current=limits.job_peak
                if c.windll.kernel32.QueryInformationJobObject(None,28,c.byref(usage),c.sizeof(usage),None):
                    current=usage.current
                available=min(available,max(0,limits.job_limit-current))
            if limits.basic.flags&0x100:available=min(available,max(0,limits.process_limit-limits.process_peak))
    available_gb=available/1e9
    return max(.01,current_gb + fraction*available_gb)

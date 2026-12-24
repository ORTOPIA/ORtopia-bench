"""P0433 set partitioning over feasible geographic delivery routes."""
import numpy as np
from scipy.sparse import csc_matrix
from types import SimpleNamespace


def csc_model(env,A,cost,sense,rhs,types,ub=None,maximize=False,qobj=None,lb=None):
 return SimpleNamespace(A=A.tocsr(),c=np.array(cost,dtype=float),op=np.array(sense,dtype='S1'),b=np.array(rhs,dtype=float),typ=np.array(types,dtype='S1'),ub=ub,lb=lb,maximize=maximize,qobj=qobj,ObjCon=0.,Params=SimpleNamespace())


def build(env,d,a):
    c=a['cost'];indices=a['customers'];n=d['customers'];A=csc_matrix((np.ones(len(indices)),indices,a['colptr']),shape=(n,len(c)))
    return csc_model(env,A,c,np.full(n,b'='),np.ones(n),np.full(len(c),b'B')),None,lambda x:{'selected':np.flatnonzero(x>.5).astype('i4')}


def verify(d,a,s):
    selected=s['selected'];idx=a['customers'];off=a['colptr'];cost=a['cost'];flags=np.zeros(len(cost),dtype=bool);flags[selected]=True
    usage=np.bincount(idx[np.repeat(flags,np.diff(off))],minlength=d['customers'])
    return dict(passed=bool(np.all(usage==1) and len(np.unique(selected))==len(selected)),objective=float(cost[selected].astype('i8').sum()))

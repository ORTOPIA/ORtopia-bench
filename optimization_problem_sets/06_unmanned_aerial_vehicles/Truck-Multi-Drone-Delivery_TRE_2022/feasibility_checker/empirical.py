"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0191-OLIST-SP-20180119-TRUCK-MULTIDRONE') != 'P0191-OLIST-SP-20180119-TRUCK-MULTIDRONE':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (FileNotFoundError) as exc:
        return {"passed": None, "category": "missing_artifact", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


from collections import Counter
from types import SimpleNamespace
import itertools

def evaluate(raw,s):
    v=s['decisions']
    submitted=s
    class Audit:
        def __init__(self,*args):
            self.Params=SimpleNamespace();self.rows=Counter();self.seen=set();self.integer=0
        def addVar(self,name,vtype=None,lb=0):
            assert name not in self.seen;self.seen.add(name);z=v[name]
            assert type(z) in (int,float) and math.isfinite(z) and z>=lb
            if vtype=='binary':
                assert z in (0,1);self.integer+=1
            return z
        def addVars(self,*axes,name,**kw):
            return {(k[0] if len(k)==1 else k):self.addVar(name+'['+','.join(map(str,k))+']',**kw) for k in itertools.product(*axes)}
        def addConstr(self,ok,name='unnamed'):
            self.rows[name]+=1
            assert ok,(name,self.rows[name])
        def setObjective(self,obj,sense):
            assert sense=='min' and obj==v['completion']
    d=raw['model_data'];V=d['V'];C=d['C'];CU=d['C_U'];CT=d['C_T'];U=d['U'];S=d['S'];last=S[-1];end=d['end'];M=d['M'];get=lambda name,*ix:d[name][','.join(map(str,ix))]
    m=Audit()
    y=m.addVars(V,S,vtype='binary',name='y');x=m.addVars(C,U,S,vtype='binary',name='x');w=m.addVars(C,C,S,vtype='binary',name='w');aT=m.addVars(S,lb=0,name='aT');dT=m.addVars(S,lb=0,name='dT');aU=m.addVars(C,lb=0,name='aU');dU=m.addVars(C,lb=0,name='dU');b=m.addVars(C,lb=0,name='b');e=m.addVars(C,lb=0,name='e');t=m.addVar(lb=0,name='completion');ss=sum
    X=lambda i,s:ss(x[i,u,s] for u in U) if s in S else 0
    H=lambda s:ss(get('H',j)*y[j,s] for j in V)
    G=lambda s:ss(get('G',j)*y[j,s] for j in V)
    Y=lambda i:ss(y[i,s] for s in S)
    m.setObjective(t,'min');m.addConstr(t>=aT[last],name='2');m.addConstr(aT[0]==0,name='time_origin')
    for i in C:
     m.addConstr(t>=aU[i]+get('G',end)*X(i,last-1),name='3')
     for u in U:m.addConstr(x[i,u,last]==0,name='no_launch_after_final')
     if i in CT:
      m.addConstr(Y(i)==1,name='truck_only')
      for u,s in itertools.product(U,S):m.addConstr(x[i,u,s]==0,name='truck_only_drone_domain')
     else:m.addConstr(ss(x[i,u,s] for u in U for s in S[:-1])+Y(i)==1,name='service')
     m.addConstr(e[i]>=b[i]+get('VT',i)-M*(1-Y(i)),name='25');m.addConstr(b[i]<=M*Y(i),name='26');m.addConstr(e[i]<=M*Y(i),name='27')
    m.addConstr(y[0,0]==1);m.addConstr(y[end,last]==1)
    for i in V:
     if i!=end:m.addConstr(Y(i)<=1,name='node_once')
    for s in S:
     m.addConstr(ss(y[i,s] for i in V)==1,name='stop_one');m.addConstr(dT[s]>=aT[s],name='15')
     if s<last:
      m.addConstr(y[end,s]<=y[end,s+1],name='absorbing_end')
      for i,j in itertools.product(V,V):m.addConstr(aT[s+1]>=dT[s]+get('RT',i,j)-M*(2-y[i,s]-y[j,s+1]),name='14')
     for u in U:m.addConstr(ss(x[i,u,s] for i in C)<=1,name='one_launch')
     for i in C:
      m.addConstr(dT[s]>=dU[i]-M*(1-X(i,s)),name='17');m.addConstr(dU[i]>=aT[s]+H(s)-M*(1-X(i,s)),name='19');m.addConstr(b[i]>=aT[s]-M*(1-y[i,s]),name='24')
      if s>0:
       m.addConstr(dT[s]>=aU[i]+G(s)-M*(1-X(i,s-1)),name='16');m.addConstr(dT[s]>=e[i]-M*(1-y[i,s]),name='18')
      if s<last:
       m.addConstr(aU[i]>=aT[s+1]-M*(1-X(i,s)),name='22')
       for j in C:
        for u in U:m.addConstr(dU[j]>=aU[i]+G(s)+H(s)-M*(2-x[i,u,s]-x[j,u,s+1]),name='20')
       for start,stop in itertools.product(V,V):
        m.addConstr(aU[i]>=dU[i]+ss(get('RU',start,i,stop,u)*x[i,u,s] for u in U)+get('VU',i)-M*(3-X(i,s)-y[start,s]-y[stop,s+1]),name='21')
        m.addConstr(aU[i]-dU[i]<=ss(get('E',start,i,stop,u)*x[i,u,s] for u in U)+M*(3-X(i,s)-y[start,s]-y[stop,s+1]),name='23')
     for i,j in itertools.product(C,C):
      if i>j:m.addConstr(w[i,j,s]+w[j,i,s]>=X(i,s)+X(j,s)+(X(i,s-1)+X(j,s-1)+y[i,s]+y[j,s]-1 if s>0 else -1),name='28_29')
      m.addConstr(dU[i]>=dU[j]+H(s)-M*(3-w[j,i,s]-X(i,s)-X(j,s)),name='31')
      m.addConstr(b[i]>=dU[j]-M*(3-w[j,i,s]-y[i,s]-X(j,s)),name='36')
      m.addConstr(dU[i]>=e[j]+H(s)-M*(3-w[j,i,s]-X(i,s)-y[j,s]),name='37')
      if s>0:
       m.addConstr(aU[i]>=aU[j]+G(s)-M*(3-w[j,i,s]-X(i,s-1)-X(j,s-1)),name='30')
       m.addConstr(aU[j]>=dU[i]-M*(2+w[j,i,s]-X(j,s-1)-X(i,s)),name='32')
       m.addConstr(dU[i]>=aU[j]+G(s)+H(s)-M*(3-w[j,i,s]-X(j,s-1)-X(i,s)),name='33')
       m.addConstr(aU[i]>=e[j]-M*(3-w[j,i,s]-X(i,s-1)-y[j,s]),name='34')
       m.addConstr(b[i]>=aU[j]+G(s)-M*(3-w[j,i,s]-X(j,s-1)-y[i,s]),name='35')
    s=submitted
    assert m.seen==set(v)
    d=raw['model_data'];C=d['C'];U=d['U'];end=d['end']
    def val(f,*inds):return v[f+'['+','.join(map(str,inds))+']']
    def at(f,*inds):return d[f][','.join(map(str,inds))]
    route=[next(i for i in d['V'] if val('y',i,t)) for t in d['S']]
    assert route==s['route'];used=Counter();flights=[]
    for t,i in enumerate(route):
        work=[]
        if i in C:
            work.append((val('b',i),val('e',i),'service',i));used[i]+=1
        if t>0:
            assert val('aT',t)>=val('dT',t-1)+at('RT',route[t-1],i)
        for j,u in itertools.product(C,U):
            if val('x',j,u,t):
                k=route[t+1];take=val('dU',j);land=val('aU',j);used[j]+=1
                assert max(val('aT',t+1),take+at('RU',i,j,k,u)+at('VU',j))<=land<=take+at('E',i,j,k,u)
                work.append((take-at('H',i),take,'launch',j));flights.append([i,j,k,u])
            if t and val('x',j,u,t-1):
                land=val('aU',j);work.append((land,land+at('G',i),'recover',j))
        work.sort()
        code={'service':'B','launch':'L','recover':'R'}
        assert s['stop_operations'][t]==[dict(operation=code[n],customer=j,begin=a,end=b)for a,b,n,j in work]
        assert all(val('aT',t)<=b<e<=val('dT',t) for b,e,_,_ in work)
        assert all(x[1]<=y[0] for x,y in zip(work,work[1:]))
    assert used==Counter(C)
    assert len(s['stop_operations'])==len(route)
    assert v['completion']<=raw['completion_upper_bound_seconds']
    return v['completion']

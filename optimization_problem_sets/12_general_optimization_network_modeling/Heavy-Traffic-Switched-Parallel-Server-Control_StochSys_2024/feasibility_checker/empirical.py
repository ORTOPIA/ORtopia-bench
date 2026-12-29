"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as R


def near(x,y):
    return math.isclose(float(x),float(y),rel_tol=1e-12,abs_tol=1e-12)


def evaluate(x, s):
    if 'finite_support' in x: return renewed(x,s)
    lam = list(map(R,x["arrival_rates"]))
    h = list(map(R,x["holding_costs"]))
    a = R(x["discount_per_minute"])

    v = [list(map(R,row)) for row in x["service_rates"]]
    record = s["selected"]
    roots = record["geometric_roots"]
    assignments = record["server_per_class_zero_based"]
    assert len(roots) == 2 and sorted(assignments) == [0,1] and all(type(i) is int for i in assignments)
    for i,r in enumerate(roots):
        m = v[i][assignments[i]]
        assert 0 < r < 1 and near(float(m)*r*r - float(lam[i]+m+a)*r + float(lam[i]), 0), "Invalid discounted queue root"
    cost = sum(float(holding/a)*r/(1-r) for holding,r in zip(h,roots,strict=True))
    assert near(record["cost"],cost) and near(s["finite_n1_feasible_cost"],cost)
    return cost



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "Discounted two-class queue cost for the submitted allocation",
            "optimality_checked": False, "value": score}

from fractions import Fraction as R
import math, itertools
from functools import lru_cache
def seq(x):
 a,b,h,l=([R(t) for t in x[k]]for k in ['class_factor','server_factor','holding_costs','arrival_rates'])
 mu=[list(map(R,t))for t in x['service_rates']]
 assert sum(b)==sum(t/u for t,u in zip(l,a))==1
 assert all(mu[i][k]==a[i]*b[k]!=l[i] for i in (0,1) for k in (0,1))
 q=l[0]/a[0];g=float(R(x['discount_per_minute']));assert g>0
 s2=[];law=[]
 for y,f in zip(x['finite_support'],l+sum(mu,[]),strict=True):
  v=[(R(u),R(w)) for u,w in y]
  assert all(u>0 and w>0 for u,w in v) and sum(w for u,w in v)==sum(u*w for u,w in v)==1
  k=sum(w*u**2 for u,w in v)-1;assert k>0
  s2.append(k)
  times=[(u/(f+R(1,32)),float(w)) for u,w in v]
  assert all(u.denominator==1 for u,w in times)
  law.append([(int(u),w) for u,w in times])
 p=int(h[1]*a[1]>h[0]*a[0]);end=[]
 for u in (max(R(0),q-b[1]),min(q,b[0])):
  v=[u/b[0],(q-u)/b[1]];z=[v,[1-t for t in v]]
  assert sum(t==0 for r in z for t in r)==1
  assert all(sum(mu[i][k]*z[i][k]for k in range(2))==l[i] for i in range(2))
  var=sum((l[i]*s2[i]+sum(mu[i][k]*z[i][k]*s2[2+2*i+k]for k in range(2)))/a[i]**2 for i in range(2))
  end.append(dict(effort=[[str(t) for t in r]for r in z],variance=str(var),drift=0,policy='P' if 0 in z[p] else 'T2'))
 assert end[0]['effort']!=end[1]['effort']
 j=int(R(end[1]['variance'])<R(end[0]['variance']))
 lim=float(h[1-p]*a[1-p])*math.sqrt(float(R(end[j]['variance']))/(2*g))/g
 cert=dict(extremes=end,active=j,branch=end[j]['policy'],limiting_cost=lim,order=8,primitive_moments=[str(sum(R(w)*R(t)**8 for t,w in y)) for y in x['finite_support']],threshold_power='9/20')
 return law,g,list(map(float,h)),cert

def value505(x,d):
 law,g,h,seqcert=seq(x)
 assert d['sequence']==seqcert or (abs(d['sequence']['limiting_cost']-seqcert['limiting_cost'])<1e-9 and {**d['sequence'],'limiting_cost':0}=={**seqcert,'limiting_cost':0})
 # At the handover, busy agents finish the current call. Later work at each
 # station is FCFS. Discounted completions satisfy a Lindley workload recursion.
 H=d['pool_until'];perm=d['station_for_class'];priority=d['priority'];first=d['first_server']
 assert type(H)==int and H>=0 and sorted(perm)==[0,1] and first in (0,1) and priority in (0,1)
 beta=math.exp(-g)
 def suffix(i):
  arr=law[i];serv=law[2+i*2+perm[i]]
  delta=sum(p*beta**u for u,p in arr)
  n=math.ceil(math.log(1e-12*(1-delta))/math.log(delta))
  # uniform truncation bound delta^n/(1-delta) on all workloads
  M=max(u for y in law for u,p in y)
  size=M*(H+2)
  G=[0.]*(size+n*M+1)
  sp=max(u for u,p in serv)
  de=[(p*beta**u,u) for u,p in arr]
  D=sum(p*beta**u for u,p in serv)
  wt=[D*beta**k for k in range(len(G))]
  for j in range(n-1,-1,-1):
   L=size+j*sp+1
   z=[v*G[max(0,k-u)] for v,u in de[:1] for k in range(L+sp)]
   for v,u in de[1:]:
    for k in range(L+sp):z[k]+=v*G[max(0,k-u)]
   G=[wt[k]+sum(p*z[k+u] for u,p in serv) for k in range(L)]
  @lru_cache(None)
  def terminal(q,t,r):
   # q unassigned calls, next arrival t minutes ahead. r unavailable minutes.
   if q==0:return beta**t/(1-delta)-beta**t*G[max(r-t,0)]
   return 1+sum(p*(terminal(q-1,t,r+u)-beta**(r+u)) for u,p in serv)
  return terminal
 later=[suffix(i) for i in (0,1)]
 # Boundary state is observed before dispatch. Residuals only drive the
 # probability recursion. Dispatch sees queue counts and busy flags alone.
 states={(0,0,u,v,0,0,0,0):p*q for (u,p),(v,q) in itertools.product(*law[:2])}
 total=0.;used=[0.]*4
 for t in range(H+1):
  nxt={}
  for (i,j,u,v,y,r,z,w),prob in states.items():
   q=[i+int(u==0),j+int(v==0)];who=[y,z];rest=[r,w]
   choices=[law[0] if u==0 else [(u,1)],law[1] if v==0 else [(v,1)]]
   if t==H:
    term=sum(h[who[k]]*(1-beta**rest[k])for k in (0,1) if rest[k])
    for k in (0,1):term+=h[k]*sum(pr*later[k](q[k],a,rest[perm[k]])for a,pr in choices[k])
    total+=prob*beta**t*term/g
    continue
   for k in (first,1-first):
    if not rest[k] and sum(q):
     a=priority if q[priority] else 1-priority
     q[a]-=1;who[k]=a;rest[k]=-1;used[2*a+k]+=prob
   total+=prob*beta**t*(1-beta)/g*(sum(h[k]*q[k] for k in (0,1))+sum(h[who[k]] for k in (0,1) if rest[k]))
   for k in (0,1):choices.append(law[2+who[k]*2+k]if rest[k]<0 else [(max(1,rest[k]),1)])
   for (a,p1),(b,p2),(c,p3),(e,p4) in itertools.product(*choices):
    key=(q[0],q[1],a-1,b-1,who[0] if c>1 else 0,c-1,who[1] if e>1 else 0,e-1)
    nxt[key]=nxt.get(key,0.)+prob*p1*p2*p3*p4
  if t<H:
   assert abs(sum(nxt.values())-1)<1e-9
   states=nxt
 return total,used,len(states)
def renewed(x,d):
 v,u,n=value505(x,d)
 assert math.isfinite(v) and abs(v-d['cost'])<1e-7 and len(d['starts'])==4 and all(abs(a-b)<1.e-8 for a,b in zip(u,d['starts']))
 return v

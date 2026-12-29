"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'field_case_20261207') != 'field_case_20261207':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def fixed_verify(c, s):
    A = c['training_counts']
    B = c['evaluation_counts']
    p = c['prices_cents']
    i = c['brands'].index(s['fixed_offer'])
    N = c['periods']
    assert all((n > 0 for n in A + B)) and all((0 < F(n, max(B)) <= 1 for n in B))

    def revenue(j, counts):
        return F(counts[j] * p[j], (max(counts) + counts[j]) * max(p))
    assert revenue(i, A) == max((revenue(j, A) for j in (0, 1)))
    target = max([F(0)] + [revenue(j, B) for j in (0, 1)])
    return N * (target - revenue(i, B))

from functools import lru_cache

def legacy_verify(c,s):
    A,B,p,N = c['training_counts'],c['evaluation_counts'],c['prices_cents'],c['periods']
    assert c['capacity']==1 and c['brands']==['CH','MM'] and len(A)==len(B)==len(p)==2
    assert type(N)==int and N==sum(B) and all(type(i)==int and i>0 for i in A+B+p)
    cap=F(c['contamination_cap'])
    assert 0<=cap<1 and c['outside_weight_rule']=='assign outside mass equal to the larger within-pair count in each split'
    assert s.keys()=={'fixed_offer'} or s.keys()=={'policy','rounds_per_item'}
    if 'fixed_offer' in s:
        return fixed_verify(c,s)
    assert s['policy']=='alternating_then_empirical_revenue'
    m=s['rounds_per_item']
    assert type(m)==int and 1<=m and 2*m<N
    tr=[F(n*price,max(A)+n) for n,price in zip(A,p)]
    tie=int(tr[1]>tr[0])
    prob=[F(n,max(B)+n) for n in B]
    rev=[prob[j]*p[j]/max(p) for j in (0,1)]
    gap=[max(rev)-v for v in rev]
    @lru_cache(None)
    def value(t,a,b,k):
        if t==2*m:
            j=tie if a*p[0]==b*p[1] else int(a*p[0]<b*p[1])
            return (N-t)*gap[j]
        j=t%2
        def nextv(y,left):
            return value(t+1,a+(1-j)*y,b+j*y,left)
        q=prob[j]
        continuation=(1-q)*nextv(0,k)+q*nextv(1,k)
        if k:
            continuation=max(continuation,nextv(0,k-1),nextv(1,k-1))
        return gap[j]+continuation
    return value(0,0,0,int(N*cap))

def verify(c,s):
    if s.get('policy')!='conditional_two_stage':
        return legacy_verify(c,s)
    assert set(s)=={'policy'}
    A,B,p,N=c['training_counts'],c['evaluation_counts'],c['prices_cents'],c['periods']
    assert c['capacity']==1 and c['brands']==['CH','MM'] and len(A)==len(B)==len(p)==2
    assert type(N)==int and N==sum(B) and all(type(i)==int and i>0 for i in A+B+p)
    cap=F(c['contamination_cap'])
    assert 0<=cap<1 and c['outside_weight_rule']=='assign outside mass equal to the larger within-pair count in each split'
    # All policy choices use only training, prices, public horizon and upper bound.
    train=[F(n,max(A)+n)for n in A];j=int(p[1]*train[1]>p[0]*train[0])
    m=min(min(A),(N-1)//2)
    assert m>=1
    h=int(N*cap)
    def explore(a):
        return a+h<m*train[j]
    def final(a,b):
        # Any permitted reclassification of at most h purchases leaves the challenger ahead.
        return (1-j) if all(max(0,b-h+i)*p[1-j]>min(m,a+i)*p[j]for i in range(min(m,h)+1)) else j
    # Evaluation environment and residual attack budget never enter explore or final.
    P=[F(n,max(B)+n) for n in B]
    revenues=[P[w]*p[w]/max(p) for w in (0,1)]
    gap=[max(revenues)-q for q in revenues]
    @lru_cache(None)
    def value(t,a,b,hleft):
        if t==m and not explore(a):
            return (N-t)*gap[j]
        if t==2*m:
            return (N-t)*gap[final(a,b)]
        item=j if t<m else 1-j
        def nxt(o,z):
            return value(t+1,a+(t<m)*o,b+(t>=m)*o,z)
        v=(1-P[item])*nxt(0,hleft)+P[item]*nxt(1,hleft)
        if hleft:v=max(v,nxt(0,hleft-1),nxt(1,hleft-1))
        return gap[item]+v
    return value(0,0,0,h)

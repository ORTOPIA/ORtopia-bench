"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0206-PAS-OEL-BLESSING-1139D') != 'P0206-PAS-OEL-BLESSING-1139D':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    # The candidate and the model must use the same exact decimal arithmetic.
    model = json.loads(instance.read_bytes(), parse_float=Fraction)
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


import itertools
import collections
from types import SimpleNamespace
from fractions import Fraction

def keyname(name,ix):return name+'['+','.join(map(str,ix))+']'
class Declarations:
 def __init__(self,backend):
  self.backend=backend;self.Params=SimpleNamespace()
 def addVars(self,*axes,vtype='C',lb=0,name):
  out={}
  for ix in itertools.product(*axes):
   if len(ix)==1 and isinstance(ix[0],tuple):ix=ix[0]
   key=ix[0] if len(ix)==1 else ix
   out[key]=self.backend.var(keyname(name,ix),vtype)
  return out
 def addConstr(self,expr,name):self.backend.row(name,expr)
 def setObjective(self,expr):self.backend.obj(expr)

def evaluate(d,r):
    values=r['nonzero_variables']
    assert isinstance(values,dict)
    assert all(type(x) in (int,float) and math.isfinite(x) for x in values.values())
    names=set()
    class Check:
        def var(self,name,typ):
            assert name not in names
            names.add(name)
            x=Fraction(str(values.get(name,0)))
            assert x>=0 and (typ!='B' or x in (0,1)),name
            return x
        def row(self,name,condition):
            assert condition,name
        def obj(self,x):
            self.value=x
    V=range(len(d['SV']));P=range(1,d['P']+1);J=range(1,d['T']+1);G=range(1,d['C']+1);I=range(1,d['I']+1);T=d['T'];NP=d['P'];C=d['C'];eta=d['eta']
    H={k:d['SV'][k]['H_k'] for k in V};R={k:d['SV'][k]['R_k'] for k in V};L={k:d['L_k_offset'][str(k)] for k in V}
    m=Declarations(Check())
    binary=lambda *sets,name:m.addVars(*sets,vtype='B',name=name)
    pi=binary(V,P,name='pi');sig=binary(V,P,name='sigma');ab=binary(V,J,name='alpha');be=binary(V,J,name='beta');ga=binary(V,J,name='gamma');pairs=[(k,l) for k in V for l in V if k!=l];x=binary(pairs,name='x');y=binary(pairs,name='y')
    Q=binary(G,P,J,name='Q');S=binary(G,P,J,name='S');X=binary(I,G,J,name='X');Z=binary(V,P,J,name='Z')
    b=m.addVars(V,lb=0,name='b');t=m.addVars(V,lb=0,name='t');c=m.addVars(V,lb=0,name='c');omega=m.addVars(J,G,lb=0,name='omega');theta=m.addVars(J,G,lb=0,name='theta');lam=m.addVars(J,P,G,lb=0,name='lambda');mu=m.addVars(V,P,J,lb=0,name='mu');delta=m.addVars(V,P,J,lb=0,name='delta');gam=m.addVars(V,P,lb=0,name='Gamma')
    def row(expr,name,*ix):m.addConstr(expr,name=name+'_'+('_'.join(map(str,ix))))
    for k in V:
        for l in V:
            if k<l:
                row(x[l,k]+x[k,l]+y[l,k]+y[k,l]>=1,'e2',k,l);row(x[l,k]+x[k,l]<=1,'e3',k,l);row(y[l,k]+y[k,l]<=1,'e4',k,l)
        row(t[k]>=R[k],'e5',k);row(b[k]<=NP-H[k],'e6',k);row(b[k]==sum(p*pi[k,p] for p in P),'e7',k);row(sum(sig[k,p] for p in P)==H[k],'e8',k);row(sum(pi[k,p] for p in P)==1,'e9',k)
        for p in P:
            if p>1:row(pi[k,p]>=sig[k,p]-sig[k,p-1],'e10',k,p);row(pi[k,p]<=1-sig[k,p-1],'e13',k,p)
            else:row(pi[k,p]>=sig[k,p],'e11',k)
            row(pi[k,p]<=sig[k,p],'e12',k,p)
            for l in V:
                if k!=l:row(y[k,l]+sum(pi[k,mm] for mm in range(max(p-H[k]+1,1),NP+1))+pi[l,p]<=2,'e14',k,l,p)
        row(t[k]==sum(j*ab[k,j] for j in J),'e15',k);row(sum(ab[k,j] for j in J)==1,'e17',k)
        for j in J:
            row(c[k]>=(j+1)*be[k,j],'e16',k,j)
            if j>1:row(ab[k,j]>=be[k,j]-be[k,j-1],'e18',k,j);row(ab[k,j]<=1-be[k,j-1],'e21',k,j)
            else:row(ab[k,j]>=be[k,j],'e19',k,j)
            row(ab[k,j]<=be[k,j],'e20',k,j)
            for l in V:
                if k!=l:
                    for rr in range(max(1,j-1),T+1):row(x[k,l]+be[k,rr]+be[l,j]<=2,'e22',k,l,j,rr)
            if j<T:row(ga[k,j]>=be[k,j]-be[k,j+1],'e23',k,j);row(ga[k,j]<=1-be[k,j+1],'e26',k,j)
            else:row(ga[k,j]>=be[k,j],'e24',k)
            row(ga[k,j]<=be[k,j],'e25',k,j)
        row(sum(ga[k,j] for j in J)==1,'e27',k);row(c[k]==sum((j+1)*ga[k,j] for j in J),'e28',k);row(c[k]>=t[k]+sum(be[k,j] for j in J),'e29',k)
    for j in J:
        for g in G:
            bg=d['B_gj'][str(g)][str(j)];row(sum(S[g,p,j] for p in P)==1,'e30',g,j)
            row(sum(X[i,g,j] for i in I)<=bg,'e34',g,j);row(sum(Q[g,p,j] for p in P)<=omega[j,g],'e37',j,g)
            row(omega[j,g]<=d['U']*sum(Q[g,p,j] for p in P),'e44',j,g);row(theta[j,g]<=sum(d['E_i'][str(i)]*X[i,g,j] for i in I),'e46',j,g);row(theta[j,g]<=omega[j,g]*d['d'],'e47',j,g)
            for i in I:row(X[i,g,j]<=sum(Q[g,p,j] for p in P),'e35',i,g,j)
            for p in P:
                row(sum(S[gg,pp,j] for gg in G if gg<g for pp in P if pp>p)<=C*NP*(1-S[g,p,j]),'e32',g,p,j)
                row(Q[g,p,j]<=bg*S[g,p,j],'e33',g,p,j);row(Q[g,p,j]<=sum(X[i,g,j] for i in I),'e36',g,p,j)
                row(lam[j,p,g]<=theta[j,g],'e48',j,p,g);row(lam[j,p,g]<=eta*Q[g,p,j],'e49',j,p,g);row(lam[j,p,g]>=theta[j,g]-(1-Q[g,p,j])*eta,'e50',j,p,g)
        for p in P:row(sum(S[g,p,j] for g in G)<=1,'e31',j,p);row(sum(Q[g,p,j] for g in G)<=sum(delta[k,p,j] for k in V),'e58',p,j)
        for i in I:row(sum(X[i,g,j] for g in G)<=d['A_ij'][str(i)][str(j)],'e38',i,j)
        row(sum(omega[j,g] for g in G)<=d['Omega_j'][str(j)],'e45',j)
    for k in V:
        for p in P:
            # Bay q starts at1. L[k,0]=0; nonexistent pi indices are zero.
            row(gam[k,p]==sum(L[k][str(q)]*pi[k,p-q+1] for q in range(1,min(H[k],p)+1)),'e54',k,p)
            row(sum(mu[k,p,j] for j in J)>=gam[k,p],'e55',k,p)
            for j in J:
                row(Z[k,p,j]<=sig[k,p],'e39',k,p,j);row(Z[k,p,j]<=be[k,j],'e40',k,p,j);row(Z[k,p,j]>=sig[k,p]+be[k,j]-1,'e41',k,p,j)
                row(t[k]<=j*Z[k,p,j]+(1-Z[k,p,j])*T,'e42',k,p,j);row(c[k]>=(j+1)*Z[k,p,j],'e43',k,p,j)
                total=sum(lam[j,p,g] for g in G);row(mu[k,p,j]<=total,'e51',k,p,j);row(mu[k,p,j]<=eta*Z[k,p,j],'e52',k,p,j);row(mu[k,p,j]>=total-(1-Z[k,p,j])*eta,'e53',k,p,j)
                row(delta[k,p,j]==gam[k,p]-sum(mu[k,p,r] for r in range(1,j)),'e56' if j==1 else 'e57',k,p,j)
    m.setObjective(sum(c[k] for k in V))
    assert set(values)<=names
    pos=values['b[0]']
    loads=d['L_k_offset']['0']
    assert r['served_boxes']==sum(loads.values())
    occupied=[[p-int(pos)+1 for g in G for p in P if Q[g,p,j]]for j in J]
    occupied=[a for a in occupied if a]
    assert r['occupied_hatches_by_slot']==occupied
    assert r['slots_by_hatch']==[sum(i in a for a in occupied)for i in range(1,1+len(loads))]
    return m.backend.value

"""Rational bound on all staffing policies. Rebuild and replay the matching witness."""
from frozen import *
from fractions import Fraction as F
from itertools import product
from scipy.optimize import linear_sum_assignment
import staff25 as mod

def main():
    start=time.time()
    d,a,rec=data('P0025')
    I,S=a['eligible'].shape
    assert d['tau']==2 and S==12
    mean=list(map(int,a['mean']))
    O,D,h,b,c,ca,lo,hi=map(lambda k:F(str(d[k])),['overtime','idle','regular_hours','call_hours','standby_cost','called_cost','beta_low','beta_high'])
    L=[lo*m+F(float(x)) for m,x in zip(mean,a['low_offset'])]
    H=[hi*m+F(float(x)) for m,x in zip(mean,a['high_offset'])]
    # Two +1 demand perturbations always fit. Use any two zero excess
    # sites to retain the full mean excess. If fewer than two, 10 of the
    # unincreased sites necessarily have a positive excess.
    excess=[(O+D)*h*m-D*l-O*u for m,l,u in zip(mean,L,H)]
    marginal=(O+D)*h
    assert min(excess)>0 and max(excess)<marginal
    order=sorted(range(S),key=lambda j:excess[j])
    baseline=sum(mean)-S
    needed=I-baseline
    assert 0<=needed<=S
    base=O*(sum(H)+2*hi-I*h)
    # k = staff not scheduled in the regular roster. q<=p<=k.
    assert ca-c-O*b<0
    penalty=O*h+ca-O*b
    assert penalty>0
    best_costs=[]
    for k in range(I+1):
        extra=max(needed-k,0)
        sum_or_ten=min(sum(excess[j]for j in order[:extra]),(S-2)*min(excess))
        best_costs.append(base+penalty*k+sum_or_ten)
    lower=min(best_costs)
    assert best_costs.index(lower)==0
    # Exact feasible policy with all 313 workers on regular shifts.
    target=np.array(mean)-1
    target[order[:needed]]+=1
    assert sum(target)==I
    sites=np.repeat(np.arange(S),target)
    idx,slots=linear_sum_assignment(~a['eligible'][:,sites])
    reg=np.zeros((I,S),dtype=np.uint8)
    reg[idx,sites[slots]]=1
    assert reg.sum()==I and np.all(reg<=a['eligible'])
    # Enumerate the complete budget set independently in rational arithmetic.
    reports=[(0,)*S]
    for i in range(S):
        for x in (-1,1):
            reports.append(tuple(int(i==r)*x for r in range(S)))
            for j in range(i):
                for y in (-1,1):
                    reports.append(tuple(int(i==r)*x+int(j==r)*y for r in range(S)))
    assert len(reports)==1+2*S*S and len(set(reports))==len(reports)
    assert set(reports)==set(map(tuple,mod.demand_set(a['mean'])-a['mean']))
    costs=[sum(max(O*(H[j]+hi*w[j]-h*int(target[j])),D*(h*int(target[j])-L[j]-lo*w[j])) for j in range(S)) for w in reports]
    upper=max(costs)
    assert upper==lower
    sol=dict(regular=np.packbits(reg),standby=np.packbits(np.zeros(I,'u1')),
             called=np.packbits(np.zeros(len(reports)*I*S,'u1')),worst=np.array(float(upper)))
    verification=certify(mod,d,a,rec,sol)
    assert abs(verification['physical_worst_case']-float(upper))<1e-9
    rec.update(upper=float(upper),lower=float(lower),gap=0.,proof_type='exact rational on declared input numbers',exact_value=str(upper),
               rational_convention='JSON decimals are exact decimals, binary64 arrays represent dyadic rationals.',
               exact_base=str(base),exact_penalty=str(penalty),exact_excess=list(map(str,excess)),
               worst_report=list(reports[costs.index(upper)]),report_count=len(reports),
               target=target.tolist(),minimum_for_positive_k=float(min(best_costs[1:])),elapsed=time.time()-start)
    save(rec)
if __name__=='__main__':main()

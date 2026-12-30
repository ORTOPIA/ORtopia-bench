"""Independent exact scorer for P0469-MARKVEND-COOFFER. Keep oracle.json on evaluation side only."""
import hashlib,json,sys
from pathlib import Path as P
from fractions import Fraction as F
PIN='175ade8b0ea8a4f0fafdb3921b56d6e2c54d515d84c60280cf994b1abaefb4fb'
def check(pid,instance,solution,scratch=None):
    if not __debug__: raise RuntimeError("Assertions required")
    try:
        raw=P(instance).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==PIN and pid=='P0469'
        m=json.loads(raw)
        s=json.loads(P(solution).read_bytes())
        assert s['instance_id']=='field_case_20261207' and s['problem_id']==m['problem_id']==pid and s['instance_sha256']==PIN
        s.pop('benchmark',None);assert set(s)=={'instance_id','problem_id','instance_sha256','decisions'}
        assert set(s['decisions'])=={'fixed_offer'}
        j=m['brands'].index(s['decisions']['fixed_offer'])
        price=m['prices_cents'];r=[F(p,max(price)) for p in price]
        def revenue(t,o):
            assert len(t)==2 and max(t)<=o and min(t)>=0 and o>0
            return [w*F(c,c+o)for w,c in zip(r,t)]
        p=revenue(m['training_counts'],m['training_outside'])
        assert p[j]==max(p)
        o=(P(__file__).resolve().parents[1]/'solver_code/real/field_case_20261207/oracle.json').read_bytes()
        assert hashlib.sha256(o).hexdigest()==m['oracle_sha256']
        held=json.loads(o)
        b=held['evaluation_counts'];n=held['evaluation_outside'];T=m['periods']
        assert T==sum(b)+n and F(m['contamination_cap'])==F(T-1,T)
        q=revenue(b,n)
        regret=T*(max(q)-q[j])
        return dict(passed=True,optimality_checked=regret==0,value=float(regret),exact=str(regret),lower=0,upper=str(regret),scope='fixed brand empirical clause')
    except (ValueError,KeyError,TypeError,AssertionError,ArithmeticError) as e:
        return dict(passed=False,reason=str(e)or 'invalid instance, candidate or oracle')

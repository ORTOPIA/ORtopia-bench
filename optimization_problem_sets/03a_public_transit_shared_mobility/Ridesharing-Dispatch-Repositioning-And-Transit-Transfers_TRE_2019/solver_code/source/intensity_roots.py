"""Exact algebraic queue intensities for the primary author's root convention."""
from decimal import Decimal
from fractions import Fraction as F
from hashlib import sha256
import json
from math import factorial
from pathlib import Path


def ensure_positive_root(servers, waiting, reliability, digits=24):
    m,b,eta=servers,waiting,F(reliability)
    assert isinstance(m,int) and m>=1 and isinstance(b,int) and b>=0 and 0<eta<1
    co=[(m-k)*factorial(m)*m**b//factorial(k) for k in range(m)]
    # sign of (16)'s left side minus its threshold at x / den, x>0.
    degree=m+b+1;den=10**digits
    coeffs=[(eta.denominator-eta.numerator)*c*den**(degree-k) for k,c in enumerate(co)]
    def sign(x):
        val=0
        for c in reversed(coeffs):val=val*x+c
        return val-eta.denominator*x**degree
    a=0;c=m*den
    while sign(c)>0:c*=2
    while c-a>1:
        mid=(a+c)//2
        if sign(mid)>0:a=mid
        else:c=mid
    assert sign(a)>=0 and sign(c)<=0
    return F(a,den),F(c,den)


if __name__=="__main__":
    base=Path(__file__).resolve().parent
    ref=base/"rho_0_95_m_40_b0.txt"
    author=[s.strip() for s in ref.read_text("ascii").splitlines() if s.strip()]
    assert len(author)==40
    official=[]
    for servers,token in enumerate(author,1):
        a,b=ensure_positive_root(servers,0,F(19,20))
        value=F(Decimal(token));rounding=F(Decimal(1).scaleb(Decimal(token).as_tuple().exponent))/2
        inside=value-rounding<=a<=b<=value+rounding
        official.append(dict(servers=servers,reported=token,root_lower=str(a),root_upper=str(b),within_reported_rounding=inside,absolute_difference_upper=str(max(abs(a-value),abs(b-value)))))
    items={}
    for servers in range(1,23):
        a,b=ensure_positive_root(servers,0,F(1,2))
        items[servers]=[str(a),str(b)]
    r=dict(author_data="https://raw.githubusercontent.com/BUILTNYU/data_bimodal_ridesharing/303f8806add13cdc7390a0efee268be0eb7c0d2a/rho_0_95_m_40_b0.txt",
           author_sha256=sha256(ref.read_bytes()).hexdigest(),equation="(16), unique positive equality root; the left side is strictly decreasing on positive reals",
           native_author_eta="19/20",native_author_comparison=official,
           generated_case_eta="1/2",generated_case_b=0,generated_case_root_enclosures=items,interval_width_at_most="1/1000000000000000000000000")
    (base/"intensity_root_certificate.json").write_text(json.dumps(r,indent=2)+"\n","utf8")
    print(sum(v["within_reported_rounding"] for v in official),max(float(F(v["absolute_difference_upper"])) for v in official))

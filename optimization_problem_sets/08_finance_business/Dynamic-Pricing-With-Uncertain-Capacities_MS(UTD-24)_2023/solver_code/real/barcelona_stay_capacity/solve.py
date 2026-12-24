"""Construct a symmetric pooling perfect Bayesian equilibrium from the calibrated prior."""
from fractions import Fraction as F
from pathlib import Path
import json
root=Path(__file__).resolve().parent
def as_strings(nums):return [str(v) for v in nums]
def prices(b):
    # Every continuous piece is stored as (a0 + a1*p)/(b0 + b1*p).
    return dict(posterior=str(b),support_endpoints=as_strings([b,F(1)]),
        winner_if_stock=dict(numerator=as_strings([-b,F(1)]),denominator=as_strings([0,1-b]),atom_at_1='0'),
        nonseller=dict(numerator=as_strings([-b,F(1)]),denominator=as_strings([0,F(1)]),atom_at_1=str(b)))
def construct(p):
    a=F(p['capacity_type_prior']);assert 0<a<1
    return dict(equilibrium='symmetric pooling PBE',price_1_by_type={'one':str(a),'two_or_more':str(a)},
        sold_price_beliefs=dict(less_than_pool=str(a/2),equal_to_pool=str(a),greater_than_pool=str(a)),
        continuation={str(b):prices(b) for b in [a,a/2]},
        after_no_sale=dict(both_prices='0',both_in_stock=True),
        type_profits=as_strings([a,3*a/2]),ex_ante_profit_per_firm=str(a*(3-a)/2),
        normalization='All prices/profits are in units of the willingness to pay of the one buyer per period.')
if __name__=='__main__':
    result=construct(json.loads((root/'instance.json').read_bytes()))
    (root/'solution.json').write_text(json.dumps(result,indent=2)+'\n');print(result['type_profits'],result['ex_ante_profit_per_firm'])

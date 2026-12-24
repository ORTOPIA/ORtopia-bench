"""Find Cournot candidates on every product's demand and active-cost segments."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json
root=Path(__file__).resolve().parent
load=lambda n:json.loads((root/n).read_bytes())
i=load('instance.json');stores=load(i['retailer_file'])
products={}
for col,k in enumerate(i['product_order'],2):
    by_county=Counter()
    for row in stores:by_county[row[1]]+=row[col]
    ref={g:i['county_reference_cents'][g][k] for g in by_county}
    costs={v:entry[k] for v,entry in i['supplier_cost_cents'].items()}
    boundaries=sorted({0,*costs.values(),*(2*v for v in ref.values())})
    for lower,upper in zip(boundaries,boundaries[1:]):
        mid=F(lower+upper,2)
        buyers=[g for g in by_county if mid<2*ref[g]]
        sellers=[v for v in costs if costs[v]<mid]
        if not buyers or not sellers:continue
        K=sum(F(by_county[g],ref[g]) for g in buyers)
        base=2*sum(by_county[g] for g in buyers)
        price=(base/K+sum(costs[v] for v in sellers))/(1+len(sellers))
        if lower<=price<=upper:
            production={v:K*max(0,price-costs[v]) for v in costs}
            factors={g:max(F(0),2-price/ref[g]) for g in ref}
            total=sum(production.values())
            assert total==sum(by_county[g]*factors[g] for g in by_county)
            products[k]=dict(price_cents=str(price),manufacturer_bottles={v:str(y) for v,y in production.items()},
                   county_order_multiplier={g:str(x) for g,x in factors.items()},
                   total_bottles=str(total))
            break
    else:raise ArithmeticError('No candidate found on the price segments')
(root/'solution.json').write_text(json.dumps(dict(products=products,retailer_decisions='For recorded retailer j, product k, multiply its observed bottle count by its published county_order_multiplier. Quantities are continuous as in the source.'),indent=2,sort_keys=True)+'\n')

import hashlib

from fractions import Fraction as F

import numpy as np


def verify(d,s,folder):
    if not __debug__:
        raise RuntimeError("Certificate replay requires Python without -O")
    column_path=folder/d['columns']
    column_hash=hashlib.sha256(column_path.read_bytes()).hexdigest()
    if s['id']!=d['id'] or d['column_sha256']!=column_hash or s['column_sha256']!=column_hash:
        raise ValueError("station columns, solver record or input ID changed")
    with np.load(column_path) as data:
        a={k:data[k].astype(np.int64) for k in data}
    n=d['n']; q=d['fleet']; c=d['truck_capacity']; rank=np.arange(n)
    assert all(len(v)==n for v in a.values())
    u=a['inventory_capacity']; low=a['low_demand']; high=a['high_demand']; prob=a['p_low_eighths']
    fees=n*d['fixed_cost']+a['distance_numerator']*d['twice_cost_per_distance']
    assert np.all((0<low)&(low<high)&(0<prob)&(prob<8)&(u-a['initial_stock']==c))
    assert np.all(np.diff(fees)>0) and (rank%3==0).sum()==q
    stage=s['daily_original_action_set'];assert (stage['columns'],stage['rows'],stage['nonzeros'])==(2*n+1,2*n+2,5*n+1)
    minimum={'small':100,'medium':10_000,'large':1_000_000}[d['id'].split('_')[0]]
    if min(stage['columns'],stage['rows'])<minimum:
        raise ValueError("instance scale below tier")
    reward=d['loss_penalty']; resale=d['external_price']; sale=d['initial_supplier']-q*c
    # Fixed truck fees and positive unit benefit make partial shipments dominated at the initial state.
    assert sale>=0 and np.all(fees<(reward-resale)*c*n)
    stage_value=F(int(np.sort(fees)[:q].sum()),n)-reward*q*c-resale*sale
    assert stage_value==F(stage['objective'])
    supply=F(sum(x*y for x,y in zip(d['supply'],d['supply_quarters'])),4)
    clipped=sum(F(min(x,d['supplier_capacity'])*y,4) for x,y in zip(d['supply'],d['supply_quarters']))
    supplier=-resale*supply+d['holding_supplier']*clipped
    mu8=prob*low+(8-prob)*high; limits=np.minimum(mu8,8*u); money=fees+(resale-reward)*c*n
    cap8=min(q*c*8,int(clipped*8))
    sorted_items=np.argsort(money);cum=limits[sorted_items].cumsum()
    shadow=max(0,-int(money[sorted_items[np.searchsorted(cum,cap8)]])) if cum[-1]>=cap8 else 0
    dual=F(int(np.minimum(0,money+shadow)@limits)-shadow*cap8,8*c*n)
    assert supplier+reward*F(int(mu8.sum()),8)+dual==F(s['lower_exact'])

    served=(rank//3<(d['supply'][0]//c));matched=np.zeros(n,bool)
    upper=supplier
    for cert in s['marginal_certificates']:
        capacity,l,h,p,all_days=cert['type']
        mask=(u==capacity)&(low==l)&(high==h)&(prob==p)&(served==all_days)
        assert mask.any() and not matched[mask].any(); matched|=mask
        bias=[tuple(map(F,v)) for v in cert['potentials']]; avg=list(map(F,cert['average_cycle']))
        for start in range(capacity+1):
            # Propagate the inventory mass one period at a time and check both Poisson identities.
            dist={start:F(1)}; costs=F(0);trips=F(0)
            for j in range(3):
                successor={}
                for stock,mass in dist.items():
                    for available,pr in ((True,F(1) if all_days else F(3,4)),(False,0 if all_days else F(1,4))):
                        if not pr:continue
                        qty=min(c,capacity-stock) if j==0 and available else 0
                        trips+=mass*pr*int(qty>0); costs+=mass*pr*resale*qty
                        for demand,pd in ((l,F(p,8)),(h,F(8-p,8))):
                            weight=mass*pr*pd; after=stock+qty-demand; end=max(0,after)
                            costs+=weight*(d['holding_customer']*end+reward*max(0,-after))
                            successor[end]=successor.get(end,0)+weight
                dist=successor
            assert sum(dist.values())==1
            for k,total in enumerate((costs,trips)):
                assert avg[k]+bias[start][k]==total+sum(m*bias[x][k] for x,m in dist.items())
        upper+=(int(mask.sum())*avg[0]+F(int(fees[mask].sum()),n)*avg[1])/3
    assert matched.all() and upper==F(s['upper_exact']) and F(s['lower_exact'])<=upper
    return True

"""Construct an exact sparse primal and affine dual for Adelman's P1 and D1."""
import json
from fractions import Fraction as F
from pathlib import Path

def solve(data):
    groups=data['classes']; c=data['capacity']; horizon=data['horizon']
    sample=sum(g['training_invoices'] for g in groups)
    p=[F(g['training_invoices'],sample) for g in groups]
    fares=[F(g['gross_pence'],g['training_invoices']) for g in groups]
    def premium(v):return sum(prob*max(F(0),fare-v) for prob,fare in zip(p,fares))
    for bid in sorted(set(fares)):
        next_bid=F(0); tail=[]
        for t in range(horizon,0,-1):
            value_one=next_bid+premium(next_bid)
            if value_one>=bid:
                cross=t
                tail.append([t,bid,next_bid,value_one-bid])
                break
            tail.append([t,value_one,next_bid,F(0)]);next_bid=value_one
        else:continue
        if cross<=1:continue
        high=sum(prob for prob,fare in zip(p,fares) if fare>bid)
        tied=sum(prob for prob,fare in zip(p,fares) if fare==bid)
        take=F(c-1,cross-1);fraction=(take-high)/tied
        if not 0<=fraction<=1:continue
        shift=premium(bid)
        theta=(cross-1)*shift+sum(q[3] for q in tail)
        return dict(currency='GBP',value_gbp=str((theta+c*bid)/100),optimal=True,
                    price_threshold_pence=str(bid),early_tie_fraction=str(fraction),
                    early_mean_consumption=str(take),early_dual_offset_step_pence=str(shift),
                    first_tail_period=cross,tail=[dict(t=t,bid=str(v),next_bid=str(n),offset_step=str(s)) for t,v,n,s in reversed(tail)])
    # When the best fare is dominant the limiting bid need not equal any fare.
    # At a one-unit continuation value K_t, both zero stock and stock one
    # satisfy the dual with equality. The mean entering this suffix may be fractional.
    next_bid=F(0);tail=[]
    for cross in range(horizon,1,-1):
        bid=next_bid+premium(next_bid)
        tail.append([cross,bid,next_bid,F(0)])
        take=sum(prob for prob,fare in zip(p,fares) if fare>bid)
        entering=c-(cross-1)*take
        if 0<=entering<=1 and entering+take>=1:
            shift=premium(bid)
            theta=(cross-1)*shift
            return dict(currency='GBP',value_gbp=str((theta+c*bid)/100),optimal=True,
                        price_threshold_pence=str(bid),early_tie_fraction='0',
                        early_mean_consumption=str(take),early_dual_offset_step_pence=str(shift),
                        first_tail_period=cross,tail=[dict(t=t,bid=str(v),next_bid=str(n),offset_step=str(s)) for t,v,n,s in reversed(tail)])
        next_bid=bid
    raise RuntimeError('No matching primal and dual construction, do not register.')
if __name__=='__main__':
    print(json.dumps(solve(json.loads(Path('instance.json').read_text())),indent=2))

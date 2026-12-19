"""P0195 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    gg=s['shipped'];over=s['overflow'];v,mu,beta=s['coaches'],s['reserved'],s['freight'];b=d['k1'];r=d['k2']
    ok=all(np.isfinite(z).all() and np.all(z==np.rint(z)) and np.min(z)>=0 for z in (v,mu,beta,gg,over))
    ok=ok and max(mu.max(),beta.max())<=1 and np.all((mu<=v)&(v<=d['coaches']*mu))
    ok=ok and np.array_equal(gg.sum(axis=1)+over,a['demand'])
    loads=gg.sum(axis=2)
    ok=ok and np.all(loads[:,:b]<=d['c1']) and np.all(loads[:,b:b+r]<=a['spare']*(1-mu)+d['c2']*v)
    onboard=np.zeros(loads.shape,dtype='i8')
    for station in range(d['stations']):
        ins=gg[:,:,a['origin']==station].sum(axis=2);outs=gg[:,:,a['end']==station].sum(axis=2)
        onboard+=ins-outs
        ok=ok and np.all(onboard>=0) and np.all(ins+outs<=a['handling'][:,station]) and np.all(onboard[:,b+r:]<=d['c3']*beta)
    ok=ok and np.all(onboard==0)
    receipts=np.einsum('wki,ki->w',gg,a['revenue']-a['tariff'])-over@a['penalty']
    objective=a['weights']@receipts/a['weights'].sum()-a['coach_cost']@v-a['train_cost']@beta
    return dict(passed=bool(ok),objective=float(objective))

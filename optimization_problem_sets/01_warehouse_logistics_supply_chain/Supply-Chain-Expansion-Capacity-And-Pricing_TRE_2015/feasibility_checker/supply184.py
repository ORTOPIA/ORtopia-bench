"""P0184 registered large-instance feasibility checks."""

import numpy as np

def dimensions(d):
    return tuple(d[k] for k in ('plants','warehouses','customers','products','processes','options','prices','years','subperiods'))

def verify(d,a,s):
    P,W,C,M,O,E,L,T,N=dimensions(d);F=T*N;year=np.arange(F)//N
    wi,wj=np.where(~np.eye(W,dtype=bool));J=len(wi)
    shapes=dict(X=(T,P),Y=(T,W),Z=(T,P,E,O),D=(F,M,L),Q=(F,P,M),H=(F,W,M),PW=(F,P,W,M),
                WW=(F,J,M),WC=(F,W,C,M),G=(T,P,O),U=(F,C,M,L),Nc=(T,),cash=(T+1,))
    if any(k not in s or s[k].shape!=v or not np.isfinite(s[k]).all() for k,v in shapes.items()):return dict(passed=False)
    X,Y,Z,D,Q,H,pw,ww,wc,G,U,Nc,cash=[np.asarray(s[k]) for k in shapes]
    bad=0.;tol=8e-5
    def violation(*items):
        nonlocal bad
        for mat in items:bad=max(bad,float(np.max(mat,initial=0)))
    for k in shapes:violation(-s[k])
    for b in (X,Y,Z,D):violation(b-1,abs(b-np.rint(b)))
    for cells,start in ((X,a['X0']),(Y,a['Y0'])):violation(start-cells[0],cells[:-1]-cells[1:])
    violation(abs(Q-pw.sum(2)),abs(D.sum(2)-1),U-a['Dem']*D[:,None,:,:],
              abs(wc.sum(1)+U.sum(3)-(a['Dem']*D[:,None,:,:]).sum(3)))
    violation(pw@a['c_F']-Y[year,None,:]*a['UF_p'][None,:,None],
              ww@a['c_F']-Y[year[:,None],wj]*a['UF_w'][wi],
              wc@a['c_F']-a['UF_w'][None,:,None])
    inflow=s['PW'].sum(1);outflow=wc.sum(2);pipeline=(pw/a['f_pw'][None,:,:,None]).sum(1)
    for w in range(W):
        incoming=wj==w;leaving=wi==w
        inflow[:,w]+=ww[:,incoming,:].sum(1);outflow[:,w]+=ww[:,leaving,:].sum(1)
        pipeline[:,w]+=(ww[:,incoming,:]/a['f_ww'][wi[incoming],w][None,:,None]).sum(1)
    beginning=np.concatenate([a['H0'][None,:,:],H[:-1]],axis=0)
    violation(abs(beginning+inflow-H-outflow),(H+pipeline)@a['c_SW']-Y[year]*a['SW'],
              outflow@a['c_OW']-Y[year]*a['OW'])
    total=np.cumsum((Z*a['K']).sum(2),axis=0)
    violation(Z.sum(2)-X[:,:,None],abs(total-G),Q@a['c_M'].T-G[year]*a['Umax'],G@a['c_Cap']-X*a['Capmax'])
    newx=np.diff(np.vstack([a['X0'],X]),axis=0);newy=np.diff(np.vstack([a['Y0'],Y]),axis=0)
    expense=(newx*a['CO_plant']).sum(1)+(newy*a['CO_wh']).sum(1)+(Z*a['CA']).sum((1,2,3))
    violation(abs(Nc-expense),abs(cash[:-1]+Nc-a['B']-np.r_[0.,cash[:T-1]*a['IR'][:T-1]]),abs(cash[-1]-cash[-2]*a['IR'][T-1]))
    sales=float(((a['Dem']*D[:,None,:,:]-U)*a['PR'][:,None,:,:]).sum())
    costs=(float((Q*a['MC'].sum(1)).sum())+float(((H+.5*pipeline)*a['HC']).sum())+float((U.sum(3)*a['SC']).sum())+
           float((pw*a['TC_pw']).sum())+float((ww*a['TC_ww'][wi,wj]).sum())+float((wc*a['TC_wc']).sum())+
           float((np.cumsum(Z,axis=0)*a['CC']).sum())+float((X*a['CU_plant']).sum())+float((Y*a['CU_wh']).sum()))
    obj=sales-costs+float(cash[-1]*a['IR'][T])
    return dict(passed=bad<=tol,objective=obj,max_violation=bad,fulfilled_revenue=sales,terminal_cash=float(cash[-1]),
                installed_options=int(np.rint(Z).sum()),used_customer_arcs=int(np.count_nonzero(wc>tol)),
                end_of_year_stock=float(H[N-1::N].sum()),unmet_quantity=float(U.sum()))

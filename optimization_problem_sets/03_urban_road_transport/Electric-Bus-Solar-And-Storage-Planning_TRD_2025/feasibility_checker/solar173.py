"""P0173 registered large-instance feasibility checks."""

import numpy as np

def mapping(d,a):
    n,H=d['trips'],d['minutes']
    start_time=a['finish'][:,None]+a['transfer']
    i,j=np.nonzero(start_time<=a['start'][None,:])
    count=a['start'][j]-start_time[i,j]
    link=np.repeat(np.arange(len(i),dtype='i4'),count)
    t=(np.arange(len(link),dtype='i4')+np.repeat(start_time[i,j]-(np.cumsum(count)-count),count)).astype('i4')
    endtime=a['finish']+a['return_minutes'];count=H-endtime
    bus=np.repeat(np.arange(n,dtype='i4'),count)
    td=(np.arange(len(bus),dtype='i4')+np.repeat(endtime-(np.cumsum(count)-count),count)).astype('i4')
    return i,j,link,t,bus,td

def verify(d,a,s):
    n,H,B=d['trips'],d['minutes'],d['sites'];i,j,edge,t,bus,td=mapping(d,a)
    tol=2.e-5;lo=.1*d['battery'];hi=.9*d['battery']
    if not all(np.isfinite(v).all() for v in s.values()):return dict(passed=False,objective=0.)
    ok=True
    for k in ('start','end','x','chargers','ell','dep','mode'):
        v=s[k];top=n if k=='chargers' else 1.
        ok &= bool(np.max(abs(v-np.rint(v)))<=tol and v.min()>=-tol and v.max()<=top+tol)
    st=s['start']>.5;end=s['end']>.5;x=s['x']>.5;q=s['q'];qd=s['qd'];nc=s['chargers']
    ok &= np.all(st+np.bincount(j,weights=x.astype(float),minlength=n)==1) and np.all(end+np.bincount(i,weights=x.astype(float),minlength=n)==1)
    ok &= np.all(q>=lo-tol) and np.all(q<=hi+tol) and np.all(qd>=lo-tol) and np.all(qd<=hi+tol)
    ok &= np.all(q[st]<=hi-a['outbound'][st]-a['trip'][st]+tol) and np.all(qd[end]<=q[end]-a['end_energy'][end]+tol)
    ok &= np.all(nc@a['charger_power']<=a['installed_cap']+tol) and np.all(nc[:-1].sum(axis=1)<=n+tol)
    p=s['p'];ell=s['ell'];dep=s['dep'];dp=s['dp'];kmax=np.minimum(d['bus_power'],a['charger_power'])
    ok &= np.all(ell<=x[edge]+tol) and np.all(p>=-tol) and np.all(p<=d['bus_power']*ell+tol)
    energy=np.bincount(edge,weights=p,minlength=len(i))/60
    ok &= np.all(q[j[x]]<=q[i[x]]+energy[x]-a['dead'][i[x],j[x]]-a['trip'][j[x]]+tol)
    ok &= np.all(q[i]+energy<=hi+tol) and np.all(dep.sum(axis=1)<=end[bus]+tol) and np.all(dp>=-tol) and np.all(dp<=dep*kmax+tol)
    energy=np.bincount(bus,weights=dp.sum(axis=1),minlength=n)/60;ok &= np.all(qd[end]+energy[end]>=hi-tol)
    D=np.zeros((B,H));plugs=np.zeros_like(D);station=a['site'][i[edge]]
    np.add.at(D,(station,t),p);np.add.at(plugs,(station,t),ell)
    ok &= np.all(plugs[:-1]<=nc[:-1].sum(axis=1)[:,None]+tol) and np.all(D[:-1]<=(nc[:-1]@a['charger_power'])[:,None]+tol)
    for k in range(len(kmax)):
        count=np.bincount(td,weights=dep[:,k],minlength=H)
        ok &= np.all(count<=nc[-1,k]+tol)
        np.add.at(D[-1],td,dp[:,k])
    pv=s['pc'];E=s['eb'];pdir=s['direct'];ch=s['ch'];dis=s['dis'];grid=s['grid'];e=s['soc'];mode=s['mode'];comp=s['comp']
    ok &= all(v.min()>=-tol for v in (pv,E,pdir,ch,dis,grid,comp))
    ok &= np.all(pv<=d['pv_max']+tol) and np.all(E<=d['bes_max']+tol)
    ok &= np.all(pdir+ch<=pv[:,None,None]*a['pv']+tol) and np.all(pdir+dis+grid>=D[:,None,:]-tol) and np.all(grid<=a['grid_cap'][:,None,None]+tol)
    prev=np.concatenate([np.broadcast_to(.5*E[:,None,None],(B,3,1)),e[:,:,:-1]],axis=2)
    ok &= np.max(abs(e-prev-d['charge_eff']*ch/60+dis/(60*d['discharge_eff'])))<=tol
    ok &= np.all(e>=.1*E[:,None,None]-tol) and np.all(e<=.9*E[:,None,None]+tol) and np.all(e[:,:,-1]>=.5*E[:,None]-tol)
    ok &= np.all(ch<=.5*E[:,None,None]+tol) and np.all(dis<=.5*E[:,None,None]+tol) and np.all(ch<=.5*d['bes_max']*mode+tol) and np.all(dis<=.5*d['bes_max']*(1-mode)+tol)
    F=-a['load'][:,None,:]+pdir+dis-D[:,None,:];G=-.33*a['load']+comp
    voltage=1.+a['resistance'][:,None,None]*F+a['reactance'][:,None,None]*G[:,None,:]
    ok &= np.all(np.abs(F)<=a['grid_cap'][:,None,None]+tol) and np.all(np.abs(G)<=a['grid_cap'][:,None]+tol)
    ok &= np.all(comp<=a['qcap'][:,None]+tol) and voltage.min()>=.9-tol and voltage.max()<=1.05+tol
    capital=d['bus_cost']*st.sum()+(nc*a['charger_cost']).sum()+pv.sum()*d['pv_unit_cost']+E.sum()*d['bes_unit_cost']
    value=d['pvf']*capital+(grid*a['price']).sum()/180
    return dict(passed=bool(ok),objective=float(value),pv_kw=float(pv.sum()),storage_kwh=float(E.sum()),
                common_bus_count=int(st.sum()),voltage_min=float(voltage.min()),voltage_max=float(voltage.max()))

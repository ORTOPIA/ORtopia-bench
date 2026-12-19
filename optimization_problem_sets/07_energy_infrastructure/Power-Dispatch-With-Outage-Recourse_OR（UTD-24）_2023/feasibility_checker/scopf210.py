"""P0210 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    try:
        n,e,g,h=(d[k] for k in ('buses','branches','generators','cases'));f,t=a['f'],a['t'];b=a['unit_bus'];y=a['y'];tap=a['tap'];ge=np.arange(g);ed=np.arange(e);worst=0.;J=0.;thermal=0.;flow=0.
        def chk(x):
            nonlocal worst
            z=np.asarray(x);worst=max(worst,float(np.max(z,initial=0))) if np.isfinite(z).all() else np.inf
        p0=s['pg'][0];v0=s['vm'][0]
        for h0 in range(h):
            active=ge!=a['out_g'][h0];online=ed!=a['out_e'][h0];R=a['rating']*(a['emergency'] if h0 else 1.);p=s['pg'][h0];q=s['qg'][h0];vm=s['vm'][h0];sh=s['shunt'][h0];freq=float(s['frequency'][h0,0]);V=s['vr'][h0]+1j*s['vi'][h0]
            chk(abs(abs(V)-vm));chk(a['vlo']-(.025 if h0 else 0.)-vm);chk(vm-a['vhi']-(.025 if h0 else 0.));chk(abs(sh)-a['shunt']);chk(abs(V[0].imag));chk(-V[0].real)
            chk(-p);chk(p-active*a['pmax']);chk(active*a['qmin']-q);chk(q-active*a['qmax']);chk(abs(freq)-(d['frequency_limit'] if h0 else 0))
            if h0:
                chk(abs(p-active*np.clip(p0+a['alpha']*freq,0.,a['pmax'])))
                dv=(vm-v0)[b][active];qs=q[active];chk(np.minimum(np.maximum(dv,0.),qs-a['qmin'][active]));chk(np.minimum(np.maximum(-dv,0.),a['qmax'][active]-qs))
            u=V[f]/tap;it=(y*(V[t]-u)+1j*a['b_ch'][1]*V[t])*online;ifr=((y*(u-V[t])+1j*a['b_ch'][0]*u)/np.conj(tap))*online;net=np.zeros(n,complex);np.add.at(net,f,ifr);np.add.at(net,t,it)
            supp=(V*np.conj(net))-1j*sh*abs(V)**2 + a['p_load']+1j*a['q_load'];np.add.at(supp,b,-p-1j*q)
            resid=s['p_imb'][h0]+1j*s['q_imb'][h0];chk(abs(supp-resid));penalty=0.
            for j,(imb,pr) in enumerate(((abs(resid.real),a['p_price']),(abs(resid.imag),a['q_price']))):penalty+=np.sum(pr*(imb+3*np.maximum(0,imb-a['imb_kink'][j])))
            for u0,cur,k in ((f,ifr,'slackf'),(t,it,'slackt')):
                sl=s[k][h0];chk(-sl);chk(np.where(online,0,abs(sl)));chk(vm[u0]*(abs(cur)-R)-sl);penalty+=np.sum(a['flow_price']*(sl+3*np.maximum(0.,sl-a['flow_kink'])));thermal+=float(sl.sum());flow+=float(abs(cur).sum())
            J+=float(penalty)/(h-1 if h0 else 1)
        J+=float(np.sum(a['gen_price']*p0+a['gen_increment']*np.maximum(0.,p0-a['gen_kink'])))
        return dict(passed=bool(worst<3e-5),objective=J,maximum_violation=worst,terminal_overload_sum=thermal,total_current_magnitude=flow)
    except (ValueError,TypeError,KeyError,IndexError):return dict(passed=False,objective=0.)

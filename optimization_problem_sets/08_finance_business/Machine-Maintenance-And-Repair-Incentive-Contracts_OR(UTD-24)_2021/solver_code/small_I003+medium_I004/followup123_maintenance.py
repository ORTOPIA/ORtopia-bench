"""A posteriori residual bounds for the two-state continuous promise contracts."""
import math
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve

def drifting(k,d,v,rv):
    r,lu,lu0,ld,ld0,cu,cd,R=[d[j] for j in ('r','mu_up','mu_up_shirk','mu_down','mu_down_shirk','c_up','c_down','R')]
    bu,bd=cu/(lu0-lu),cd/(ld-ld0)
    if k.startswith('code/'):
        assert set(v['contract_by_initial_state'].values())=={'drifting_promise'};p=v['drifting_promise_contract'];A=p['cap_A'];w0=p['initial_promise']
        assert math.isclose(p['failure_loss'],bu) and math.isclose(p['recovery_gain_min'],bd) and p['up_state_rule']['lottery_landing_L_star']==0 and p['down_state_rule']['q']==0 and 'max(beta_d_grid, failure_loss - W)' in p['down_state_rule']['H'] and 'when W reaches 0 while down' in p['down_state_rule']['termination']
    else:
        A=v['W_cap'];w0=v['initial_promise'];assert np.isclose(bu,v['beta_u']) and np.isclose(bd,v['beta_d']) and 'H=-beta_u' in v['up_rule'] and 'H=max(beta_d, beta_u-W_-)' in v['down_rule'] and 'on recovery' in v['lump_payment_rule'] and 'reaches 0' in v['termination_rule']
    assert A>bu+bd and all(0<w<=A for w in w0.values()) and w0['u']>=bu and r*A<ld*bd
    # Approximate only the discounted probability of downward termination.  Value accounting
    # then avoids cancellation between large jumps in two different continuation utilities.
    gross=np.linalg.solve(np.array([[r+lu,-lu],[-ld,r+ld]]),np.array([R-cu,-cd]))
    outside=np.linalg.solve(np.array([[r+lu0,-lu0],[-ld0,r+ld0]]),np.array([R,0]))
    assert np.all(gross>outside)
    assert (lu0-lu)*(gross[0]-gross[1])>cu and (ld-ld0)*(gross[0]-gross[1])>cd
    N=round(A/(bd/8));grid=np.linspace(0,A,N+1);grid=np.sort(np.r_[grid,bu,bu-bd])
    # merge nearly identical nodes to avoid spurious subnormal derivative regions
    grid=grid[np.r_[True,np.diff(grid)>1e-12]];grid[0]=0.;grid[-1]=A
    idbu=int(np.argmin(abs(grid-bu)));grid[idbu]=bu
    up=grid[idbu:];dn=grid;gu=[up,dn];offset=[0,len(up)];size=len(up)+len(dn);I=[];J=[];X=[];rhs=np.zeros(size)
    def insert(i,j,z):I.append(i);J.append(j);X.append(z)
    for s,gg in enumerate(gu):
        og=gu[1-s];rate=(lu,ld)[s]
        for i,x in enumerate(gg):
            ix=offset[s]+i
            if s and i==0:insert(ix,ix,1.);rhs[ix]=1;continue
            H=max(bd,bu-x);target=x-bu if not s else min(A,x+H);dr=r*x+lu*bu if not s else r*x-ld*H;edge=(not s and i==len(gg)-1)
            j=min(len(og)-2,max(0,int(np.searchsorted(og,target,side='right'))-1));t=np.clip((target-og[j])/(og[j+1]-og[j]),0,1)
            insert(ix,offset[1-s]+j,-rate*(1-t));insert(ix,offset[1-s]+j+1,-rate*t)
            diag=r+rate
            if not edge:
                nxt=i+(1 if dr>0 else -1);flow=abs(dr/(gg[nxt]-x));diag+=flow;insert(ix,offset[s]+nxt,-flow)
            insert(ix,ix,diag)
    V=spsolve(coo_matrix((X,(I,J)),shape=(size,size)).tocsr(),rhs);vu=V[:len(up)];vd=V[len(up):]
    errs=[]
    # For each segment, residual rV - drift*V' - rate*(V_after-V) is affine.
    # Include original nodes (both one-sided slopes), derivative switch, cap and every inverse image of a jump interpolation node.
    for s,gg in enumerate(gu):
        w=vu if not s else vd;og=gu[1-s];other=vd if not s else vu;rate=(lu,ld)[s]
        pts=np.unique(np.clip(np.r_[gg,og+bu] if not s else np.r_[gg,og-bd,bu-bd,A-bd],gg[0],gg[-1]))
        pts=pts[np.r_[True,np.diff(pts)>1e-13]]
        mid=(pts[1:]+pts[:-1])/2;idx=np.searchsorted(gg,mid)-1;slope=np.diff(w)[idx]/np.diff(gg)[idx]
        for x in (pts[:-1],pts[1:]):
            P=np.interp(x,gg,w);H=np.maximum(bd,bu-x);q=x-bu if not s else np.minimum(A,x+H);dr=r*x+lu*bu if not s else r*x-ld*H
            res=r*P-dr*slope-rate*(np.interp(q,og,other)-P)
            errs.extend((res.min(),res.max()))
        if not s:errs.append(r*w[-1]-rate*(np.interp(A-bu,og,other)-w[-1]))
    # Discounted Dynkin comparison includes a terminal boundary at 0. Shift the
    # approximate solution by extrema residual/r, enlarged by a floating allowance.
    prof={};probs={};allow=1e-5
    low,hi=min(0,min(errs))/r-allow,max(0,max(errs))/r+allow
    for s,tag in enumerate(('u','d')):
        P=np.interp(w0[tag],gu[s],[vu,vd][s]);l=max(0,P-hi);h=min(1,P-low);probs[tag]=[float(l),float(h)]
        delta=gross[1]-outside[1];prof['up' if s==0 else 'down']=[float(gross[s]-w0[tag]-h*delta-allow),float(gross[s]-w0[tag]-l*delta+allow)]
    first={tag:float(gross[s]+allow) for s,tag in enumerate(('up','down'))}
    gaps={tag:(first[tag]-v[0])/v[0] for tag,v in prof.items()};assert min(gaps.values())>=0
    return dict(outcome='feasible',objective={'intervals_by_initial_state':prof},reference=rv,discounted_termination_probability=probs,first_best_upper_by_state=first,global_gap_upper=max(gaps.values()),global_gap_upper_by_initial_state=gaps,residual_certificate={'grid_nodes':len(grid),'termination_value_boundary':1,'residual_extrema':list(map(float,[min(errs),max(errs)])),'floating_allowance':allow},scope='原连续承诺合同：工作状态故障损失β_u，维修状态回收后至少达到β_u，超出上限的承诺当期支付。对两态确定性漂移与Poisson跳跃的终止折现因子解线性方程，以分段线性偏置函数在所有折点和逆像上的单侧残差给上下界。毛收益减初始承诺，再减停工后相对全努力的折现损失，得到两态原利润区间。通过全努力相对停工和两态偷懒的社会Bellman不等式给全局上界。')

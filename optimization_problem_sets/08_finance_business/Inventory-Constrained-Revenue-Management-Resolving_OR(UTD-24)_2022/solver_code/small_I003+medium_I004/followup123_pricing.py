from functools import lru_cache
import base64,hashlib,json,math,zlib
import numpy as np
from numba import njit

@njit
def small_bound(h,x,a,b,tail,n):
    V=np.zeros(x*n+1); ar=np.arange(x*n+1)
    for t in range(h):
        Q=np.zeros_like(V)
        for k in range(n,4*n):
            low=k/n; p=(a-low)/b
            for ix in ar:
                w=0.
                for shock,prob in zip((-1,0,1),(tail,1-2*tail,tail)):
                    j=k+shock*n
                    sold=min(ix,j+1)/n
                    w+=prob*(p*sold+V[max(0,ix-j)])
                Q[ix]=max(Q[ix],w)
        V=Q
    return V[-1]+1e-8

@lru_cache(None)
def certified_bound(h,x,a,b,tail):
    # Use the nonnegative dual of the total-sales constraint for every quota and real price.
    lam=max(0.,(a-2*x/h)/b);pl,ph=(a-4)/b,(a-1)/b
    p=min(ph,max(pl,(a+b*lam)/(2*b)))
    U=lam*x+h*max(0.,(p-lam)*(a-b*p))+1e-8
    if h<=20:
        U=min(U,small_bound(h,x,a,b,tail,256))
    return U

def prices(key,d,v,ref):
    h,x=d['horizon'],int(d['inventory']);a,b,tail=[d[k] for k in ('intercept','slope','shock_tail')];lo,hi=d['continuous_price_interval'];n=1
    if key=='harness/small/P0515':
        pp=np.asarray(v['policy_price']);rates=np.asarray(v['policy_demand_level']);assert 'policy_price[t-1][round(y)]' in v['policy_rule']
    elif key=='harness/medium/P0515':
        pp=np.asarray(v['policy_price']);rates=np.asarray(v['policy_demand']);assert 'forward period' in v['policy_layout']
    elif key=='harness/large/P0515':
        obj=base64.b64decode(v['policy_file'],validate=True);assert hashlib.sha256(obj).hexdigest()==v['policy_sha256'];m=json.loads(obj)
        p=m['policy'];assert p['action_table_dtype']=='uint8' and p['action_table_shape']==[h,x+1] and 'forward period' in p['action_table_order']
        buf=zlib.decompress(base64.b64decode(p['action_table_zlib_base64'],validate=True));assert len(buf)==h*(x+1); idx=np.frombuffer(buf,dtype=np.uint8).reshape(h,x+1)
        rates=np.asarray(m['menu']['mean_demands'])[idx];pp=np.asarray(m['menu']['prices'])[idx]
    elif key=='code/medium/P0515':
        pp=np.asarray(v['policy_price']);rates=np.asarray(v['policy_mean_demand']);assert v['horizon']==h and v['initial_inventory']==x
    elif key=='opus/small/P0515':
        n=round(1/v['grid_step']);assert np.allclose(v['inventory_grid'][::-1],np.arange(x*n+1)/n) and 'nearest inventory grid' in v['off_grid_rule']
        pp=np.asarray(v['price_by_period'])[:,::-1];rates=np.rint((a-b*pp)*n)/n
    elif key=='code/small/P0515':
        n=round(1/v['lattice_step']);assert 'round(y/lattice_step)' in v['lookup_rule']
        pp=np.asarray(v['prices']);rates=np.rint((a-b*pp)*n)/n
    elif key=='agent/large/P0515':
        table={(z['period']-1,z['inventory']):(z['mean_demand'],z['price']) for z in v['policy']};reachable={x}
        for t in range(h):
            nxt=set()
            for y in reachable:
                if y==0:nxt.add(0);continue
                if (t,y) not in table:return dict(outcome='incomplete_decision',scope='冻结稀疏报价表按正概率路径展开；提交没有给缺项的后备定价规则。',counterexample={'period':t+1,'on_hand':y,'positive_probability':True})
                u,p=table[t,y];assert u in (1,2,3,4) and math.isclose(p,(a-u)/b,abs_tol=1e-12)
                nxt.update(max(0,y-u-s) for s in [-1,0,1])
            reachable=nxt
        return
    else:return
    assert pp.shape==(h,x*n+1) and rates.shape==pp.shape
    stock=np.arange(x*n+1);cash=0.;mass=np.zeros(len(stock));mass[-1]=1.;reachable=np.zeros(len(stock),bool);reachable[-1]=True
    for t,(ps,rt) in enumerate(zip(pp,rates)):
        assert np.max(np.abs(a-b*ps-rt))*h<1e-8
        u=np.rint(rt*n).astype(int)
        active=reachable&(stock>0);bad=np.flatnonzero(active&((ps<lo)|(ps>hi)))
        if bad.size:
            j=int(bad[0]);return dict(outcome='numeric_price_limit',scope='可达正库存状态下，冻结小数报价超出输入的闭价格区间；仅偏差在容差内时可作为浮点近似。',counterexample={'period':t+1,'nearest_inventory_grid_node':j/n,'price':ps[j],'allowed':[lo,hi],'absolute_violation':max(lo-ps[j],ps[j]-hi,0)})
        new=np.zeros_like(mass);reach=np.zeros_like(reachable)
        for z,pr in [(-1,tail),(0,1-2*tail),(1,tail)]:
            take=np.minimum(stock,u+n*z);nc=stock-take;assert nc.min()>=0 and nc.max()<=stock[-1]
            cash+=float((mass*ps)@take)*(pr/n);new+=np.bincount(nc,weights=pr*mass,minlength=len(stock));reach[nc[reachable]]=True
        mass=new;reachable=reach
    assert abs(sum(mass)-1)<1e-9
    U=certified_bound(h,x,a,b,tail);rv=ref['reference_evaluation']['value'];eps=1e-8;assert cash<U
    return dict(outcome='feasible',objective=cash,reference=rv,global_upper_bound=U,global_gap_upper=(U-cash+eps)/(cash-eps),objective_numerical_error_allowance=eps,relative_to_reference=(rv-cash)/rv,scope='原连续报价区间、已知三点噪声。对在途库存质量逐期前推，最近库存节点的舍入误差始终小于半格。上界来自销售总量拉格朗日松弛；小题再用1/256需求网格的区间Bellman，每格用左端最高报价及最大续期库存、右端最大销量，单调性支配任意连续价格。')

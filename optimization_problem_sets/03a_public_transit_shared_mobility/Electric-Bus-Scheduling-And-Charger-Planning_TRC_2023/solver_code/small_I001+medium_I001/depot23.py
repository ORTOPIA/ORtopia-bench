"""Finite bus-duty relaxation with energy propagated on individual arcs."""
import math,time,json
from pathlib import Path
from collections import defaultdict
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog,milp,Bounds,LinearConstraint


class Rows:
    def __init__(self):
        self.r=[]; self.c=[]; self.v=[]; self.rhs=[]
    def add(self,items,rhs):
        for i,w in items:
            if w:
                self.r.append(len(self.rhs));self.c.append(i);self.v.append(w)
        self.rhs.append(rhs)
    def matrix(self,n):
        return coo_matrix((self.v,(self.r,self.c)),shape=(len(self.rhs),n)).tocsr(),np.array(self.rhs)


def model(data,fine=False):
    d=data['model_data']
    T,C,K,N=(d[k] for k in ('T','C','K','N'))
    assert min(v for w in d['e_d'].values()for v in w.values())>0
    assert min(v for w in d['e_start'].values()for row in w.values()for v in row.values())>=0
    assert min(v for w in d['e_end'].values()for row in w.values()for v in row.values())>=0
    assert min(d['sigma'].values())>0
    assert set(d['C_prime'])==set(C) and d['a_upp']==1 and d['include_extension']
    q=np.array([d['q'][str(n)]for n in N])
    end=np.array([d['q_next'][str(n)]for n in N])
    assert q[0]==0 and end[-1]==1440 and np.array_equal(q[1:],end[:-1])
    rates={c:np.array([d['p'][str(n)][c]for n in N])for c in C}
    h={k:sum(d['h'][k].values())for k in K}
    assert min(h.values())>0 and min(v.min()for v in rates.values())>0
    assert set(d['F'])==set(d['finish'].values())
    assert all(set(d['Tf_i'][i])==set(d['F'])|set(d['T_i'][i])for i in T)
    assert all(set(d['Tprime_i'][i])==set(d['start'].values())|{j for j in T if i in d['T_i'][j]}for i in T)
    assert all(d['b'][i]+d['d'][i]>d['b'][i]for i in T)
    cost=[];ub=[];integer=[];eq=Rows();le=Rows();tags=[]
    cover=defaultdict(list);flow=defaultdict(list);battery=defaultdict(list)
    balance=defaultdict(list);use=defaultdict(list);energy=defaultdict(list)
    def col(v,u=1.,binary=False,tag=None):
        cost.append(v);ub.append(u);integer.append(int(binary));tags.append(tag)
        return len(cost)-1
    large=len(C)>3
    Z={c:col(d['r1'][c],1,True,'open') for c in C}
    A={c:col(d['r2'][c],d['charger_capacity'][c],True,'plug')for c in C}
    for c in C:le.add([(A[c],1),(Z[c],-d['charger_capacity'][c])],0)
    le.add([(Z[c],-1)for c in C],-1.)
    le.add([(A[c],-1)for c in C],-1.)
    occup=defaultdict(list)
    def arc(i,j,k,c,travel,spend,charge=None):
        D=d['D'][k];sig=d['sigma'][k]
        fixed=h[k]*(d['d'][i]+travel)
        lo=d['a_low']*D+d['e_d'][i][k]+(d['e_end'][i][c][k] if c else 0.)
        if charge:
            price,gmax,ready,due=charge
            fixed+=d['Omega']
            if j is None and gmax+1e-9<spend:return
        if lo>D+1e-8:return
        x=col(fixed,1.,True,(i,j,k,c))
        cover[i].append((x,1))
        flow[i,k].append((x,-1))
        b=col(0.,D)
        le.add([(x,lo),(b,-1)],0.)
        le.add([(x,-D),(b,1)],0.)
        battery[i,k].append((b,-1))
        out=[(b,1),(x,-spend)]
        if charge:
            gmax=min(gmax,D*(1-d['a_low']))
            exact=fine and not large and j is None and ready>=1050
            g=col(0. if exact else price,gmax)
            if exact:
                # Enumerate the original start and last occupied slot.
                # The earliest feasible start in the slot weakly dominates
                # later starts, and we relax any excess occupancy flags.
                choices=[];power=[]
                for n in range(np.searchsorted(end,ready-1.e-8),len(q)):
                    st=max(ready,q[n])
                    for r in range(n,len(q)):
                        mx=min(gmax,(end[r]-st)*sig)
                        if mx+1e-8<spend:continue
                        mn=max(spend,(q[r]-st)*sig)
                        if mn>mx+1.e-8:break
                        y=col(0.,1.,True,('slot',i,c,n,r))
                        w=col(rates[c][n],mx)
                        le.add([(w,1),(y,-mx)],0.)
                        le.add([(w,-1),(y,mn)],0.)
                        choices.append((y,1));power.append((w,1))
                        for z in range(n,r+1):occup[c,z].append((y,1.))
                eq.add(choices+[(x,-1)],0.)
                eq.add(power+[(g,-1)],0.)
            elif fine and j:
                # Convexify price plus compensated waiting. A later
                # slot can beat its predecessors only if cheaper.
                first=np.searchsorted(end,ready-1.e-8)
                prem=rates[c][first]-price
                if prem>1e-10:
                    y=col(1.,max(1.,prem*gmax))
                    # At any slope the best affine intercept occurs at
                    # zero energy or at the maximum admissible duration.
                    last=np.searchsorted(q,due+1.e-8,side='right')
                    st=np.maximum(q[first:last],ready)
                    cap=np.minimum(gmax,np.maximum(0.,due-st)*sig)
                    for slope in np.linspace(prem/4,prem,4):
                        intercept=max(0.,max((slope+price-rates[c][first:last])*cap-(st-ready)*h[k]))
                        le.add([(y,-1),(g,slope),(x,-intercept)],0.)

            le.add([(g,1),(x,-gmax)],0)
            le.add([(g,1),(b,1),(x,-D-d['e_d'][i][k]-d['e_end'][i][c][k])],0.)
            out.append((g,1))
            use[i,c].append((x,1));energy[c].append((g,1/sig,ready,due))
        if j is None:
            eq.add(out+[(x,-D)],0.)
            balance[c,k].append((x,-1))
        else:
            flow[j,k].append((x,1));battery[j,k].extend(out)
            le.add([(x,d['e_d'][j][k]+d['a_low']*D)]+[(a,-v) for a,v in out],0.)
    for i in T:
        direct=d['b'][i]+d['d'][i]
        for k in d['K_i'][i]:
            for c in C:
                x=col(d['l'][k]+d['t_start'][i][c]*h[k],1.,True,(None,i,k,c))
                balance[c,k].append((x,1));flow[i,k].append((x,1))
                battery[i,k].append((x,d['D'][k]-d['e_start'][i][c][k]))
            for j in [None,*d['T_i'][i]]:
                if j is not None and k not in d['K_i'][j]:continue
                if j is not None and direct+d['u'][i][j]<=d['b'][j]+1e-9:
                    arc(i,j,k,None,d['u'][i][j],d['e_d'][i][k]+d['e_u'][i][j][k])
                for c in C:
                    arrive=direct+d['t_end'][i][c]+d['lambda']
                    due=d['b'][j]-d['t_start'][j][c] if j else 1440.
                    if due<arrive-1.e-8:continue
                    first=np.searchsorted(end,arrive-1e-8)
                    last=np.searchsorted(q,due+1e-8,side='right')
                    price=rates[c][first:last].min()
                    gmax=min(d['D_max'],max(0.,due-arrive)*d['sigma'][k])
                    travel=d['t_end'][i][c]+(d['t_start'][j][c] if j else 0.)
                    spend=d['e_d'][i][k]+d['e_end'][i][c][k]+(d['e_start'][j][c][k] if j else 0.)
                    arc(i,j,k,c,travel,spend,(price,gmax,arrive,due))
    for i in T:eq.add(cover[i],1.)
    for items in flow.values():eq.add(items,0.)
    for items in balance.values():eq.add(items,0.)
    for items in battery.values():le.add([(a,-w)for a,w in items],0.)
    for (i,c),items in use.items():le.add(items+[(Z[c],-1)],0.)
    for c,items in energy.items():
        for t in np.arange(360.,1440.,60):
            le.add([(a,w) for a,w,r,due in items if r>=t]+[(A[c],t-1440)],0.)
    for (c,z),rows in occup.items():
        le.add(rows+[(A[c],-1)],0.)
    cost=np.array(cost)
    n=len(cost)
    return cost,np.array(ub),np.array(integer),eq.matrix(n),le.matrix(n),tags


def solve(n,d,a,out,deadline):
    """Unrestricted lower bound only, preserving original instance and model.

    For each selected link i->j with vehicle k, assign the original
    starting battery B_i to its b coordinate, plus charge G on this
    arc (if any). At a vertex sum incoming energy after travel minus
    outgoing b is nonnegative by source 11. At a start use row
    initial_energy. At a finish row 10 plus no_overcharge gives
    equality to full energy. Nonselected arc batteries/charges are
    zero. Depot counts and infrastructure are unchanged, and direct
    transfers use the mandatory time from row 7. Continuous charger
    occupation in each suffix is bounded by installed capacity by
    row 20 and 21. At least one charger is used by a terminating
    vehicle since all trips consume positive energy and must refill.

    A terminal service starting in its tariff period can be shifted
    to the earliest start in that period, reducing occupancy, without
    affecting the tariff or any successor. Explicit intervals are used
    for late terminal arcs on coarse-grid cases. Other charges pay
    minimum admissible tariff plus valid perspective cuts on required
    waiting and tariff premium. All discarded terms are nonnegative
    or are relaxations. Consequently only the global dual bound of
    the resulting integer optimization can certify a lower bound for
    the original problem. Its primal is never treated as feasible.
    """
    assert n in ('P0124-small','P0124-medium','P0124-large')
    out=Path(out)
    cost,ub,I,(E,b),(U,h),tags=model(d,True)
    left=deadline-time.time()-16
    if left<=0:raise TimeoutError
    print('depot LP',len(cost),len(b),len(h),flush=True)
    lp=linprog(cost,U,h,E,b,bounds=np.c_[np.zeros(len(ub)),ub],
        method='highs-ipm',options={'time_limit':max(.01,left*.42)})
    if lp.status!=0:raise ValueError('depot LP: '+lp.message)
    # Recompute a dual certificate with sign correction and bounded
    # column residuals. No primal solution value establishes a bound.
    y=lp.eqlin.marginals
    z=np.minimum(0.,lp.ineqlin.marginals)
    res=cost-E.T@y-U.T@z
    lb=float(y@b+z@h+np.minimum(0.,res)@ub)-1.e-5
    np.savez_compressed(out/'depot23_dual.npz',eq=y,le=z)
    result=dict(bound=lb,lp=lb,method='Arc battery flow, terminal plug-interval relaxation and tariff perspectives',
                columns=len(cost),rows=len(b)+len(h))
    def save():
        tmp=out/'depot23.tmp'
        tmp.write_text(json.dumps(result,allow_nan=False))
        tmp.replace(out/'depot23_certificate.json')
        print(result,flush=True)
    save()
    left=deadline-time.time()-18
    if left<3:return result
    # On the large instance, screen high reduced-cost binaries.
    # Any assignment excluded has value >= cutoff in this same
    # relaxation. The bound after screening is always capped there.
    lo=np.zeros_like(ub)
    if n.endswith('large'):
        cutoff=lb+46.
        on=(I==1)&(res>46.00001)
        off=(I==1)&(res< -46.00001)
        lo[off]=ub[off]
        ub[on]=0.
        result.update(cutoff=cutoff,screened=int(on.sum()+off.sum()))
    else:
        cutoff=math.inf
    opts={'time_limit':left,'mip_rel_gap':1.e-7,'disp':True}
    mip=milp(cost,integrality=I,bounds=Bounds(lo,ub),
             constraints=[LinearConstraint(E,b,b),LinearConstraint(U,-np.inf,h)],options=opts)
    result.update(termination=int(mip.status),message=mip.message)
    dual=getattr(mip,'mip_dual_bound',None)
    if mip.status in (0,1) and dual is not None and abs(dual)<1.e8:
        result['relaxation_solver_dual']=float(dual)
        result['bound']=max(lb,min(cutoff,float(dual))-1.e-4)
    if mip.status==2 and math.isfinite(cutoff):
        result['bound']=cutoff-1.e-4
    if getattr(mip,'x',None) is not None:
        # This vector is only a potential starting point for a separate
        # dispatch search. It is deliberately never passed to a checker.
        np.savez_compressed(out/'depot23_relaxation_only.npz',point=mip.x)
    save()
    return result


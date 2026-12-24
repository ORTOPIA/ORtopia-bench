"""Fix an integer facility allocation and optimize its continuous decisions with HiGHS. Save rational feasibility."""
import os,json,sys
from native import *
from fetch import jwrite
sys.path.insert(0,str(d.parent/'shared-tools/highs-cp312'))
import numpy as np,highspy
from fractions import Fraction as F
base,imp=impacts()
def conditional(x):
    nvars=2*C*T; idx=lambda i,k:i*T+k; off=C*T
    lp=highspy.Highs();lp.setOptionValue('output_flag',False);lp.setOptionValue('threads',1);lp.setOptionValue('time_limit',40.)
    li=[];ui=[];co=[]
    for what in ('b','r'):
        for i in range(C):
            for k in range(T):
                li.append(float((lower[i] if what=='b' else dmin)/unit)); ui.append(float(upper[i]/unit))
                co.append(float(unit*(bud_cost[i]+imp[k]/cost if what=='b' else -imp[k]*n[i]/cost)))
    lp.addVars(nvars,np.array(li),np.array(ui));lp.changeColsCost(nvars,np.arange(nvars,dtype=np.int32),np.array(co))
    vals=[];cols=[];ptr=[];rl=[];ru=[];names=[]
    def row(name,coeffs,l,u):
        names.append(name);ptr.append(len(vals));rl.append(float(l));ru.append(float(u))
        for j,a in coeffs:cols.append(j);vals.append(float(a))
    inf=highspy.kHighsInf
    for k in range(T):row(('budget',k),[(idx(i,k),1) for i in range(C)],-inf,B/unit)
    for i in range(C):
        z=F(1,x[i]);lo=lower[i]/unit;up=upper[i]/unit
        for k in range(T):
            b=idx(i,k);r=b+off
            if k:row(('drop',i,k),[(idx(i,k-1),1),(b,-1)],-inf,F(1,10))
            row(('m1',i,k),[(r,1),(b,-F(1,N))],lo*(z-F(1,N)),inf)
            row(('m2',i,k),[(r,1),(b,-1)],up*(z-1),inf)
            row(('m3',i,k),[(r,1),(b,-F(1,N))],-inf,up*(z-F(1,N)))
            row(('m4',i,k),[(r,1),(b,-1)],-inf,lo*(z-1))
    ptr.append(len(vals));lp.addRows(len(rl),np.array(rl),np.array(ru),len(vals),np.array(ptr,dtype=np.int32),np.array(cols,dtype=np.int32),np.array(vals));lp.run()
    assert lp.getModelStatus()==highspy.HighsModelStatus.kOptimal
    raw=lp.getSolution();val=raw.col_value
    lam=[0]*T;pi=[[0]*T for _ in range(C)]
    for key,y in zip(names,raw.row_dual):
        if key[0] in ('budget','drop'):
            weight=max(F(0),F(str(round(-y/unit,14))))
            if key[0]=='budget':lam[key[1]]=str(weight)
            else:pi[key[1]][key[2]]=str(weight)
    # Project to exact decimals, clip static bounds and guarantee the one-sided budget-change limits.
    bud=[]
    for i in range(C):
        v=[];anchor=max(lower[i],dmin*x[i])
        for k in range(T):
            b=F(round(val[idx(i,k)]*unit*10**6),10**6)
            b=max(anchor,min(upper[i],b))
            if k:b=max(b,v[-1]-10000)
            v.append(b)
        bud.append(v)
    opt=F(1)
    for k in range(T):
        anchor=sum(max(lower[i],dmin*x[i]) for i in range(C));allocated=sum(bud[i][k] for i in range(C))
        if allocated>B:opt=min(opt,(B-anchor)/(allocated-anchor))
    if opt<1:
        for i in range(C):
            anchor=max(lower[i],dmin*x[i]);bud[i]=[anchor+opt*(b-anchor) for b in bud[i]]
    rr=[]
    for i in range(C):
        z=F(1,x[i]);lo=lower[i];up=upper[i];v=[]
        for k,b in enumerate(bud[i]):
            least=max(dmin,lo*z+(b-lo)/N,up*z+b-up)
            greatest=min(up*z+(b-up)/N,b+lo*z-lo)
            assert least<=greatest
            v.append(least if imp[k]<=0 else greatest)
        rr.append(v)
    controls=[sum(bud[i][k]-n[i]*rr[i][k] for i in range(C))/cost for k in range(T)];st=simulate(controls);assert min(min(stage) for stage in st)>=0
    h=max(0,sum(x)-N);obj=health(st)+sum(fac_cost[i]*x[i]+sum(bud[i])*bud_cost[i] for i in range(C))+h*w['over_target']
    sol=dict(facilities=x,budget_dollars=[[str(v) for v in line] for line in bud],product_aux_dollars=[[str(v) for v in line] for line in rr],states=[[str(v) for v in row] for row in st],over_target=h,objective=float(obj),objective_floor_1e9=int(obj*10**9),state_population=S['state_population'])
    jwrite('witness.json',sol);jwrite('lp-prices.json',dict(budget=lam,drop=pi,rounding='nonnegative multipliers stated in objective units per dollar'))
    print('facility sum',sum(x),'objective',float(obj),'B usage',[round(float(sum(bud[i][k] for i in range(C))),3) for k in range(T)])
if __name__=='__main__':conditional(minimum)

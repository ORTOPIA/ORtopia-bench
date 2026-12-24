"""Sparse primal-dual convex relaxations with exact integer Lagrangian evaluation."""
from common import *
import numpy as np
import gurobipy as gp
from fractions import Fraction as F
import base64,zlib
d=read(CASE/'public'/'instance.json')
N=d['step_offsets'][-1]
P=[];Z=[];prev=[];ref=[];period=[];edges=[]
L=F(d['length'])
marg=d['minute_counts']
for i in range(1,15):
    a,b=d['step_offsets'][i-1:i+1]
    for j in range(b-a):
        branch=i in d['forecast_steps']
        parent=d['step_offsets'][i-2]+(j//9 if branch else j) if i>1 else -1
        prev.append(parent)
        z=Z[parent]if parent>=0 else 40000
        p=P[parent]if parent>=0 else 59**4
        if branch:z=(3*z+70000*(j%9))//10;p=p//59*marg[j%9]
        Z.append(z);P.append(p)
        h=i+1
        ref.append(1000*L*(3*F(h,15)**2-2*F(h,15)**3))
        period.append(i)
        stride=1
        while stride<b-a:
            if j//stride%9<8:edges.append((a+j,a+j+stride))
            stride*=9
DEN=math.lcm(*(x.denominator for x in ref))
R=[int(x*DEN)for x in ref]
GE={int(t):(math.floor(F(x)*500),math.ceil(F(y)*500))for t,(x,y)in d['forbidden_m'].items()}
# Reuse exactly re-evaluated mean-trajectory tangent lower bounds for the two
# delayed-crossing branches. They exceed the first feasible objective by >500.
late=read(OUT/'replay_audit.json')['metrics']['branches']
assert all(q['lower_exclusive_floor']>700 for q in late if q['last_upstream']>3)
assert 21000<GE[3][1]*2
weight=1000000
Scale=320000*DEN**2*10**6*59**4
lo=[0]*(2*N);hi=[12964]*N+[90000]*N
rows=[]
for k in range(N):
    t=period[k]
    p=prev[k]
    m=(3800*80000-600*Z[k])//80000
    if t==14:hi[k]=m;lo[k+N]=math.floor((L-2)*500)+1;hi[k+N]=math.ceil((L+2)*500)-1
    if t<=2:hi[k+N]=min(hi[k+N],GE[t+1][0])
    if 3<=t<=4:lo[k+N]=GE[t+1][1]
    if p<0:hi[k]=min(hi[k],m)
    else:rows.extend([((k,p),m),((p,k),m)])
pairs=np.array(edges,dtype=int)

# Seed price multipliers supplied by the sparse relaxation, with exact integer
# conversion to the common denominator. Dynamic equality sign Y_i-Y_p-U_i.
file=next(t['evidence'] for t in reversed([json.loads(l)for l in (OUT/'history.jsonl').read_text(encoding='utf-8').splitlines()])if t.get('tag')=='tree-integer-tangent')
ez,nz=json.loads(zlib.decompress(base64.b64decode(read(OUT/file)['proof']['duals_zlib_base64'])))
A=[P[k]*(80000+Z[k])*DEN**2 for k in range(N)]+[P[k]*160000*4*DEN**2 for k in range(N)]
B=[0]*N+[-P[k]*160000*4*DEN*R[k]for k in range(N)]
offset=sum(P[k]*160000*R[k]**2 for k in range(N))
r1=1000*L*(3*F(1,15)**2-2*F(1,15)**3)
fixed=F(r1*r1,2*10**6)
def shifted(eq,ineq):
    lin=B.copy();c=offset
    for k,q in enumerate(eq):
        lin[N+k]+=q;lin[k]-=q
        if prev[k]>=0:lin[N+prev[k]]-=q
    for (i,j,m),q in ineq.items():
        lin[i]+=q;lin[j]-=q;c-=m*q
    return lin,c
def minimizers(b):
    return [min(u,max(l,(a-bb)//(2*a)))for a,bb,l,u in zip(A,b,lo,hi)]
prices={(i,j,m):q for i,j,m,q in nz}
lin0,_=shifted(ez,prices)
center=minimizers(lin0)
tight=dict(prices)
for (i,j),m in rows:
    if center[i]-center[j]>=m-4:tight.setdefault((i,j,m),0)
for g,h in edges:
    for i,j in ((g,h),(h,g)):
        if center[i]-center[j]>=41:tight.setdefault((i,j,45),0)
print('sparse rows',len(tight),'scale',Scale)
env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
model=gp.Model(env=env)
model.Params.Threads=1;model.Params.Method=1
model.Params.SoftMemLimit=.4;model.Params.Presolve=0
model.Params.OptimalityTol=1e-8;model.Params.FeasibilityTol=1e-9
model.Params.TimeLimit=min(180,remaining()-20)
# Each column represents one positive or negative integer step of one scalar.
# The independent lower bound below always minimizes over the full integer box.
SCALE=320000*DEN**2
inc=[[]for _ in range(2*N)]
eq=[];extra={}
for i,p in enumerate(prev):
    cons=model.addConstr(gp.LinExpr()==center[i]+(center[N+p]if p>=0 else 0)-center[N+i])
    eq.append(cons);inc[i].append((-1,cons));inc[N+i].append((1,cons))
    if p>=0:inc[N+p].append((-1,cons))
for (i,j,m),q in tight.items():
    slack=model.addVar(obj=q/SCALE,lb=0)
    cons=model.addConstr(slack==m-center[i]+center[j])
    extra[i,j,m]=cons
    inc[i].append((1,cons));inc[j].append((-1,cons))
def weight(v):return round(F.from_float(v)*SCALE)
low=center.copy();high=center.copy()
cols=[];ind=[]
def add(i,sign):
    a=high if sign>0 else low
    y=a[i]+sign
    if y>hi[i]or y<lo[i]:return
    price=sign*(A[i]*(a[i]+y)+lin0[i])
    col=gp.Column([sign*c for c,t in inc[i]],[t for c,t in inc[i]])
    cols.append(model.addVar(lb=0,ub=1,obj=price/SCALE,column=col))
    ind.append((i,sign));a[i]=y
for i in range(2*N):
    add(i,1);add(i,-1)
def candidate():
    x=np.array(center,float)
    for (i,g),v in zip(ind,model.getAttr('X',cols)):x[i]+=v*g
    return x
def exact_dual():
    u=[v-weight(z)for v,z in zip(ez,model.getAttr('Pi',eq))]
    f={key:max(0,tight[key]-weight(c.Pi))for key,c in extra.items()}
    b,c=shifted(u,f);m=minimizers(b)
    H=c+sum((a*y+l)*y for a,y,l in zip(A,m,b))
    lb=F(H,Scale)+fixed
    return lb,u,f,m
def emit(lb,u,f):
    data=base64.b64encode(zlib.compress(json.dumps([u,[(i,j,m,q)for (i,j,m),q in f.items()if q]]).encode(),6)).decode()
    rounded=math.floor(lb*10**9)/1e9
    if rounded>gapinfo()['other']:
        bound(rounded,'convex-sequence-price','对全树速度与位置逐项展开整数凸增量。动态等式及部分变速、跨预测行定价，取整数缩放价格。严格下界由这些价格在完整整数定义域上重算，其他两个信号分支依旧有更高下界。',dict(scale=Scale,early_fraction=str(lb),duals_zlib_base64=data,late_bounds=[r['lower_exclusive_floor']for r in late[1:]]))
    print('exact dual',float(lb),'rounded',rounded)
def try_sol(x):
    y=np.rint(x[:N]).astype(int)
    bad=max(abs(y[g]-y[h])for g,h in edges)
    print('worst link',bad)
    if bad<=45:submit(dict(speed_mm_s=y.tolist()),'整数凸增量主问题')
for itn in range(25):
    model.optimize()
    print('iteration',itn,'status',model.Status,'cols',len(cols),flush=True)
    if model.Status==gp.GRB.INFEASIBLE:
        for i in range(2*N):add(i,1);add(i,-1)
        continue
    if model.Status!=gp.GRB.OPTIMAL:break
    x=candidate();idx=np.flatnonzero(abs(x-np.rint(x))>1e-6)
    print('fractional',len(idx),idx[:20].tolist(),flush=True)
    lb,u,f,opt=exact_dual()
    if itn<3:emit(lb,u,f)
    extra_cols=0
    for i,v in enumerate(opt):
        if v>high[i]or v<low[i]:
            add(i,1 if v>high[i] else -1);extra_cols+=1
    print('need',extra_cols)
    if extra_cols==0 or itn==24:
        try_sol(x)
        if itn>=3:emit(lb,u,f)
        if len(idx):
            model.Params.Presolve=1
            model.Params.MIPGap=0
            for v in cols:v.VType='B'
            model.optimize()
            if model.SolCount:try_sol(candidate())
        break

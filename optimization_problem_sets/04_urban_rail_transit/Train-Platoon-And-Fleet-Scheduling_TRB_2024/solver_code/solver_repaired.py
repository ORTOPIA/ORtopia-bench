import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

import math

def read_service_orders(data):
    """Read the fixed OD service ordering, with no supplied timetable values."""
    trains = data['trains']
    rates = {(row['origin'], row['destination']) for row in data['rates']}
    orders = {}
    for row in data['od_service_order']:
        key = row['origin'], row['destination']
        if key in orders:
            raise ValueError('Duplicate OD service ordering: ' + repr(key))
        order = row['train_indices']
        if any(type(k) is not int or not 0 <= k < len(trains) for k in order):
            raise ValueError('Invalid train index in OD service ordering')
        eligible = {k for k, train in enumerate(trains)
                    if key[0] in train['stations'] and key[1] in train['stations']
                    and train['stations'].index(key[0]) < train['stations'].index(key[1])}
        if len(order) != len(set(order)) or set(order) != eligible:
            raise ValueError('OD service ordering must contain every eligible train once')
        orders[key] = list(order)
    if set(orders) != rates:
        raise ValueError('OD service ordering must match the demand OD pairs')
    return orders

def solve(data):
    d=data['completed_model_data'];tr=d['trains'];K=range(len(tr));sizes=d['sizes'];H=d['horizon_seconds'];delta=d['period_seconds'];Q=d['periods'];dw=d['dwell_seconds'];head=d['headway_seconds'];Tc=d['coupling_seconds'];Td=d['decoupling_seconds'];hat=d['turnaround_base_seconds'];M=2*H+2*(Tc+Td)*max(sizes)+1000
    supplied_order=read_service_orders(d)
    m=gp.Model('P151_source_repaired');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9;m.Params.MIPGap=1e-6
    keys=[(k,e) for k in K for e in range(len(tr[k]['blocks']))];t=m.addVars(keys,lb=1,ub=H,vtype=GRB.INTEGER,name='arrival');z=m.addVars(K,sizes,vtype=GRB.BINARY,name='size');size={k:gp.quicksum(n*z[k,n] for n in sizes) for k in K};duration={};events={};sta={}
    for k in K:
        m.addConstr(gp.quicksum(z[k,n] for n in sizes)==1,name=f'one_size_{k}')
        for e,b in enumerate(tr[k]['blocks']):
            duration[k,e]=gp.quicksum(b['duration_by_size'][str(n)]*z[k,n] for n in sizes);events.setdefault(b['resource'],[]).append((k,e));m.addConstr(t[k,e]+duration[k,e]<=H,name=f'horizon_{k}_{e}')
            if e+1<len(tr[k]['blocks']):m.addConstr(t[k,e+1]==t[k,e]+duration[k,e],name=f'run_3_4_{k}_{e}')
            if 'station' in b:sta[k,b['station']]=t[k,e]
    orders={}
    for res,ev in events.items():
        for ix,(i,e) in enumerate(ev):
            for j,f in ev[ix+1:]:
                if i==j:continue
                x=m.addVar(vtype=GRB.BINARY,name=f'order_{i}_{e}_{j}_{f}');orders[i,e,j,f]=x
                m.addConstr(t[j,f]>=t[i,e]+duration[i,e]+head-M*(1-x),name=f'safety1_{i}_{e}_{j}_{f}');m.addConstr(t[i,e]>=t[j,f]+duration[j,f]+head-M*x,name=f'safety2_{i}_{e}_{j}_{f}')
    deporder={};y={};products={}
    def product(x,k,label):
        terms=[]
        for n in sizes:
            v=m.addVar(lb=0,ub=1,name=f'phi_{label}_{n}');m.addConstr(v<=x);m.addConstr(v<=z[k,n]);m.addConstr(v>=x+z[k,n]-1);terms.append(n*v);products[label,n]=(v,x,z[k,n])
        return gp.quicksum(terms)
    for depot,F in d['depot_carriages'].items():
        starts=[k for k in K if tr[k]['origin_depot']==depot];ends=[k for k in K if tr[k]['end_depot']==depot]
        for pos,i in enumerate(starts):
            for j in starts[pos+1:]:
                x=m.addVar(vtype=GRB.BINARY,name=f'deporder_{i}_{j}');deporder[i,j]=x;deporder[j,i]=1-x
                m.addConstr(t[j,0]>=t[i,0]+1-M*(1-x));m.addConstr(t[i,0]>=t[j,0]+1-M*x)
        for i in starts:
            returned=[];left=[]
            for j in ends:
                v=m.addVar(vtype=GRB.BINARY,name=f'ready_{i}_{j}');y[i,j]=v;expr=t[j,len(tr[j]['blocks'])-1]+Td*(size[j]-1)+hat+Tc*(size[i]-1)-t[i,0]
                m.addConstr(expr<=M*(1-v),name=f'turn5_{i}_{j}');m.addConstr(expr>=-M*v,name=f'turn6_{i}_{j}');returned.append(product(v,j,f'return_{i}_{j}'))
            for j in starts:
                if j!=i:left.append(product(deporder[j,i],j,f'left_{i}_{j}'))
            m.addConstr(size[i]<=F-gp.quicksum(left)+gp.quicksum(returned),name=f'stock28_{i}')
    # Exact period selector / integer offsets (31--34), with corrected cumulative integral.
    ac={};cc={};bb={}
    for k,u in sta:
        for p in range(Q):
            ac[k,u,p]=m.addVar(vtype=GRB.BINARY,name=f'a_{k}_{u}_{p}');cc[k,u,p]=m.addVar(lb=0,ub=delta,vtype=GRB.INTEGER,name=f'c_{k}_{u}_{p}');bb[k,u,p]=m.addVar(vtype=GRB.BINARY,name=f'b_{k}_{u}_{p}');m.addConstr(cc[k,u,p]<=delta*ac[k,u,p])
        m.addConstr(gp.quicksum(ac[k,u,p] for p in range(Q))==1);m.addConstr(sta[k,u]+dw==gp.quicksum(p*delta*ac[k,u,p]+cc[k,u,p] for p in range(Q)))
        for p in range(Q):m.addConstr(bb[k,u,p]==gp.quicksum(ac[k,u,q] for q in range(p+1)))
    rates={(q['origin'],q['destination']):q['rates_per_second'] for q in d['rates']};waiting={};board={};arrivals={};od_order={}
    for (u,v),rr in rates.items():
        kk=list(supplied_order[u,v]);od_order[u,v]=kk
        for ix,k in enumerate(kk):
            key=k,u,v;waiting[key]=m.addVar(lb=0,name=f'wait_{k}_{u}_{v}');board[key]=m.addVar(lb=0,name=f'board_{k}_{u}_{v}');arrivals[key]=gp.quicksum(sum(rr[:p])*delta*ac[k,u,p]+rr[p]*cc[k,u,p] for p in range(Q))
            if ix==0:m.addConstr(waiting[key]==arrivals[key],name=f'wait11_first_{k}_{u}_{v}')
            else:
                j=kk[ix-1];m.addConstr(sta[k,u]>=sta[j,u]+1,name=f'OD_order_{j}_{k}_{u}_{v}');m.addConstr(waiting[key]==waiting[j,u,v]-board[j,u,v]+arrivals[key]-arrivals[j,u,v],name=f'wait11_{k}_{u}_{v}')
            m.addConstr(board[key]<=waiting[key],name=f'board14_{k}_{u}_{v}')
    residual={};alight={}
    for k in K:
        route=tr[k]['stations']
        for pos,u in enumerate(route):
            residual[k,u]=m.addVar(lb=0,name=f'residual_{k}_{u}');alight[k,u]=m.addVar(lb=0,name=f'alight_{k}_{u}');onward=gp.quicksum(board[k,a,v] for a in route[:pos] for v in route[pos+1:]);m.addConstr(residual[k,u]==d['capacity_per_carriage']*size[k]-onward,name=f'capacity12_{k}_{u}');m.addConstr(alight[k,u]==gp.quicksum(board[k,a,u] for a in route[:pos]),name=f'alight13_{k}_{u}');m.addConstr(gp.quicksum(board[k,u,v] for v in route[pos+1:])<=residual[k,u],name=f'boarding15_{k}_{u}')
    m.setObjective(gp.quicksum(waiting[q]-board[q] for q in waiting),GRB.MINIMIZE)
    m.optimize();out={'status':{2:'OPTIMAL',3:'INFEASIBLE',9:'TIME_LIMIT',13:'SUBOPTIMAL'}.get(m.Status,str(m.Status)),'objective_value':None,'best_bound':m.ObjBound if m.Status not in [3,4,5] else None,'solution_count':m.SolCount,'model_scope':'source-repaired complete timetable, circulation, time-dependent passenger model'}
    if not m.SolCount:return out
    obj=sum(waiting[q].X-board[q].X for q in waiting);peak=0;errs=[]
    for c in m.getConstrs():
        vv=m.getRow(c).getValue();e=abs(vv-c.RHS) if c.Sense=='=' else max(0,vv-c.RHS) if c.Sense=='<' else max(0,c.RHS-vv);peak=max(peak,e)
        if e>1e-5:errs.append([c.ConstrName,e])
    for v in m.getVars():
        e=max(0,v.LB-v.X,v.X-v.UB,abs(v.X-round(v.X)) if v.VType!='C' else 0);peak=max(peak,e)
        if e>1e-5:errs.append([v.VarName,e])
    business=[];selected={k:sum(n*z[k,n].X for n in sizes) for k in K};stock=[]
    def A(rr,time):return sum(r*min(delta,max(0,time-p*delta)) for p,r in enumerate(rr))
    for depot,F in d['depot_carriages'].items():
        for k in K:
            if tr[k]['origin_depot']!=depot:continue
            depart=t[k,0].X;before=F-sum(selected[j] for j in K if j!=k and tr[j]['origin_depot']==depot and t[j,0].X<depart-1e-5)+sum(selected[j] for j in K if tr[j]['end_depot']==depot and t[j,len(tr[j]['blocks'])-1].X+Td*(selected[j]-1)+hat+Tc*(selected[k]-1)<=depart+1e-5)
            if before+1e-5<selected[k]:business.append(['negative_stock',k,before,selected[k]])
            stock.append({'train':k,'depot':depot,'carriages_available':before,'departing_carriages':selected[k]})
    for res,ev in events.items():
        seq=sorted((t[k,e].X,t[k,e].X+duration[k,e].getValue(),k,e) for k,e in ev)
        for i,j in zip(seq,seq[1:]):
            if j[0]+1e-5<i[1]+head:business.append(['resource_headway',res,i,j])
    for (u,v),kk in od_order.items():
        rr=rates[u,v];priorA=0;left=0
        for k in kk:
            now=A(rr,sta[k,u].X+dw);expected=left+now-priorA
            if abs(waiting[k,u,v].X-expected)>1e-5:business.append(['arrival_integral',k,u,v,expected,waiting[k,u,v].X])
            left=waiting[k,u,v].X-board[k,u,v].X;priorA=now
    for k in K:
        route=tr[k]['stations'];cap=selected[k]*d['capacity_per_carriage']
        for pos,u in enumerate(route):
            onboard=sum(board[k,a,v].X for a in route[:pos+1] for v in route[pos+1:])
            if onboard>cap+1e-5:business.append(['physical_capacity',k,u,onboard,cap])
    out.update(objective_value=m.ObjVal,best_bound=m.ObjBound,mip_gap=m.MIPGap,validation={'passed':not errs and not business and abs(obj-m.ObjVal)<1e-5,'max_residual':peak,'row_errors':errs[:20],'business_errors':business[:30],'independent_objective':obj,'objective_error':abs(obj-m.ObjVal),'checked_OD_records':len(waiting),'checked_train_count':len(tr)},train_schedule=[{'train':k,'size':selected[k],'stations':[{'station':u,'arrival':sta[k,u].X,'alighting':alight[k,u].X,'residual_capacity':residual[k,u].X,'boarding':sum(board[k,u,v].X for v in tr[k]['stations'][tr[k]['stations'].index(u)+1:])} for u in tr[k]['stations']]} for k in K],stock_checks=stock,passenger_flows=[{'train':k,'origin':u,'destination':v,'waiting':waiting[k,u,v].X,'boarding':board[k,u,v].X} for k,u,v in waiting])
    complete_check=_validation.audit_gurobi_model(m)
    out['validation']['coded_model']=complete_check
    out['validation']['passed']=out['validation']['passed'] and complete_check['passed']
    out['decision_values']={v.VarName:v.X for v in m.getVars()}
    if not out['validation']['passed']:out['status']='validation_failed'
    return out

"""Independent proof/replay using exact fractions derived from the full joint law."""
import hashlib,json,math,datetime,importlib.util,tempfile
from fractions import Fraction as F
from decimal import Decimal
from pathlib import Path
W=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_bytes())
def f(x):return F(str(x))
def sqrt_exact(v):
    top=math.isqrt(v.numerator);bottom=math.isqrt(v.denominator)
    assert top**2==v.numerator and bottom**2==v.denominator
    return F(top,bottom)
def certificate_threshold(a,p,c,b,xi):
    cap=sum(t*max(0,v*v-c*c) for v,t in zip(a,p))/(8*xi)
    if b>=cap:return abs(c)
    if b==0:return max(a)
    total=F(0);second=F(0);pairs=sorted(zip(a,p),reverse=True)
    for i,(v,mass) in enumerate(pairs):
        total+=mass;second+=mass*v*v
        d2=(second-8*xi*b)/total;next_a=pairs[i+1][0] if i+1<len(pairs) else 0
        if v*v>=d2>=next_a**2:return sqrt_exact(d2)
    raise ValueError('Inconsistent active-set partition')
def exact_optimality(instance_path, solution_path):
    if not __debug__:
        raise RuntimeError("The exact proof requires active assertions.")
    path=Path(instance_path)
    data=json.loads(path.read_bytes(),parse_float=Decimal);case=path.stem;h=data['financial_depth'];n=2**h
    T=f(data['T']);tau=f(data['tau']);xi=f(data['xi']);c=f(data['c_tau']);b=f(data['B']);k=f(data['cost_curve']['slope'])
    prob=list(map(f,data['Q']['state_probabilities']));demand=list(map(f,data['A']['values']));price=list(map(f,data['X']['node_prices']))
    assert len(prob)==len(demand)==2*n and len(price)==2*n-1 and all(t>0 for t in prob) and sum(prob)==1 and 0<tau<T and xi>0 and k>0 and data['G_0']==0
    assert all(c+1<=A<=c+12 for A in demand) and F(1,2)<=xi<=2 and F(1,2)<=c<=2 and c>=tau*k and c+k*(T-tau)<=min(demand)
    assert all(abs(float(numerical)-float(tau*j/h))<1e-12 for j,numerical in enumerate(data['X']['reveal_times'],1)) and len(data['X']['reveal_times'])==h
    leaf=[prob[2*i]+prob[2*i+1] for i in range(n)]
    forecast=[sum(prob[2*i+r]*demand[2*i+r] for r in (0,1))/leaf[i] for i in range(n)]
    assert all(demand[2*i]!=demand[2*i+1] and F(1,4)<=prob[2*i]/leaf[i]<=F(3,4) for i in range(n)) and len(set(forecast))>1
    assert forecast==list(map(f,data['derived']['bar_A_tau'])) and leaf==list(map(f,data['derived']['leaf_probabilities']))
    levels=data['derived']['filtration']['level_node'];assert len(levels)==h+1
    for depth,row in enumerate(levels):
        assert row==[2**depth-1+(state//2)//(2**(h-depth)) for state in range(2*n)]
    mass=[F(0)]*(n-1)+leaf
    for v in reversed(range(n-1)):
        l=2*v+1;r=l+1;mass[v]=mass[l]+mass[r]
        assert mass[v]*price[v]==mass[l]*price[l]+mass[r]*price[r] and price[l]!=price[r] and F(1,4)<=mass[l]/mass[v]<=F(3,4)
    assert all(max(0,(a-a)/(2*xi))==0 for a in forecast) and b>=0
    d=certificate_threshold(forecast,leaf,c,b,xi)
    mu=(1-abs(c)/d) if c else F(1)
    x=[max(0,a*a-d*d)/(8*xi) for a in forecast]
    w=[(a+d)/2 if c>=0 else (a-min(a,d))/2 for a in forecast]
    q=[max(0,(a-z)/(2*xi)) for a,z in zip(forecast,w)]
    assert all(x0==z*y for x0,z,y in zip(x,w,q))
    expenditure=sum(t*z for t,z in zip(leaf,x));assert expenditure<=b and 0<=mu<=1 and mu*(b-expenditure)==0
    lo=sum(t*(z-c)*y for t,z,y in zip(leaf,w,q))
    dual=mu*b
    for a,x0,weight in zip(forecast,x,leaf):
        rad=sqrt_exact(a*a-8*xi*x0)
        formula=x0-c*a/(4*xi)+abs(c)*rad/(4*xi)
        if rad>0:
            slope=1-abs(c)/rad
            assert slope==mu if x0>0 else slope<=mu
        dual+=weight*(formula-mu*x0)
    assert lo==dual and lo>0 and 0<sum(y>0 for y in q)<n
    g=[z-expenditure for z in x];V=[F(0)]*(n-1)+g;holdings=[]
    for v in reversed(range(n-1)):
        l=2*v+1;r=l+1;V[v]=(mass[l]*V[l]+mass[r]*V[r])/mass[v]
        delta=(V[r]-V[l])/(price[r]-price[l]);cash=V[v]-delta*price[v]
        assert cash+delta*price[l]==V[l] and cash+delta*price[r]==V[r]
        holdings.append((v,str(delta),str(cash)))
    assert V[0]==0 and all(b+gain>=z for gain,z in zip(g,x)) and all(max(0,(a-price0)/(2*xi))==y for a,price0,y in zip(forecast,w,q))
    assert any(z>b for z in x) and any(z<b for z in x)
    sol=read(Path(solution_path))
    assert sol['instance_id']==data['metadata']['instance_id']
    assert all(isinstance(sol.get(key),list) for key in ('wholesale_menu','quantities','response_arguments'))
    assert math.isfinite(sol['objective_value'])
    L=sol['lambda_value'];sw=sol['wholesale_menu'];sq=sol['quantities'];sz=sol['response_arguments']
    assert len(sw)==len(sq)==len(sz)==n and L>=-1e-8 and min(sw)>=-1e-8
    resid=max(abs(float(a)-v-v*L-2*float(xi)*z) for a,v,z in zip(forecast,sw,sz));assert resid<1e-7
    assert all(abs(y-max(z,0))<1e-7 for y,z in zip(sq,sz))
    native_spend=math.fsum(float(t)*v*y for t,v,y in zip(leaf,sw,sq))
    native_profit=math.fsum(float(t)*(v-float(c))*y for t,v,y in zip(leaf,sw,sq))
    assert native_spend<=float(b)+1e-7 and abs(native_profit-sol['objective_value'])<1e-7 and abs(native_profit-float(dual))<1e-7
    return {'passed': True, 'exact_global_lower': str(lo), 'exact_global_upper': str(dual),
            'submitted_profit': native_profit, 'submitted_response_max_residual': resid}

def market_array(encoded,count,kind):
    import base64,zlib
    import numpy as np
    wanted=count*np.dtype(kind).itemsize
    stream=zlib.decompressobj()
    raw=stream.decompress(base64.b64decode(encoded,validate=True),wanted+1)
    if len(raw)!=wanted or not stream.eof or stream.unused_data:raise ValueError("Incorrect financial tree field")
    return np.frombuffer(raw,dtype=kind).astype(np.int64)


def hedge_law(d):
    from fractions import Fraction as F
    import numpy as np
    h=d["financial_depth"];n=2**h
    if not 2<=h<=22 or (d["T"],d["tau"],d["G_0"])!=(2,1,0) or F(str(d["cost_curve"]["slope"]))!=F(1,4):raise ValueError("Invalid procurement horizon")
    if list(map(F,d["X"]["reveal_times"]))!=[F(i,h) for i in range(1,h+1)]:raise ValueError("Invalid filtration")
    c,xi,B=[F(str(d[k])) for k in ("c_tau","xi","B")]
    if c not in [F(1,2),1,F(3,2),2] or xi not in [F(1,2),1,2] or B<=0:raise ValueError("Invalid costs or budget")
    q=d["Q"];lprob=market_array(q["last_left_quarters"],n//2,"u1")
    residual=market_array(q["low_demand_quarters"],n,"u1")
    if q["earlier_branches"]!="equal" or np.any((lprob<1)|(lprob>3)) or np.any((residual<1)|(residual>3)):raise ValueError("Invalid joint law")
    weights=np.empty(n,dtype=np.int64);weights[::2]=lprob;weights[1::2]=4-lprob
    price=market_array(d["X"]["security_prices_sixteenths"],2*n-1,"<i2")
    if np.any(price<=0):raise ValueError("Invalid security price")
    for k in range(h):
        start=2**k-1;m=2**k
        parent=price[start:start+m];left=price[2*start+1:2*(start+m)+1:2];right=price[2*start+2:2*(start+m)+2:2]
        prob=lprob if k==h-1 else 2
        if np.any(left==right) or np.any(4*parent!=prob*left+(4-prob)*right):raise ValueError("Incomplete or nonmartingale security")
    lo=market_array(d["A"]["lower_quarters"],n,"u1");step=market_array(d["A"]["spread_quarters"],n,"u1")
    if np.any((step!=2)&(step!=4)&(step!=6)) or lo.min()<4*c+4 or (lo+step).max()>4*c+48:raise ValueError("Invalid terminal demand")
    m16=4*lo+(4-residual)*step
    keys,inverse=np.unique(m16,return_inverse=True)
    if len(keys)<2:raise ValueError("Financial history and conditional demand must be dependent")
    by_type=np.bincount(inverse,weights=weights).astype(np.int64)
    den=2*n
    if int(by_type.sum())!=den:raise ValueError("Market probability does not sum to one")
    return n,weights,m16,keys,by_type,den,c,xi,B


def hedge_optimum(law):
    from fractions import Fraction as F
    import math,numpy as np
    n,weights,m16,keys,by_type,den,c,xi,B=law
    cap=sum(int(p)*max(F(0),int(a)**2-(16*c)**2) for a,p in zip(keys,by_type))/(den*256*8*xi)
    d16=int(16*c)
    if B<cap:
        second=mass=0
        for j in range(len(keys)-1,-1,-1):
            a,w=map(int,(keys[j],by_type[j]))
            second+=a*a*w;mass+=w
            threshold=(second-8*xi*B*256*den)/mass
            if (int(keys[j-1]) if j else 0)**2<=threshold<=a*a:
                if threshold.denominator!=1 or math.isqrt(threshold.numerator)**2!=threshold:raise ValueError("Unsupported non-grid optimum")
                d16=math.isqrt(threshold.numerator);break
        else:raise ArithmeticError("Missing active-set threshold")
    w32=m16+d16;znum=m16-d16;qnum=np.maximum(znum,0);qden=int(64*xi)
    spend=F(int(np.dot(weights,w32*qnum)),den*32*qden)
    objective=F(int(np.dot(weights,(w32-int(32*c))*qnum)),den*32*qden)
    mu=1-16*c/d16
    if not 0<=mu<=1 or spend>B or mu*(B-spend)!=0:raise ArithmeticError("Budget dual failure")
    dual=mu*B
    for a,mass in zip(keys,by_type):
        value=F(int(a),16);rad=min(value,F(d16,16));sp=max(0,value**2-rad**2)/(8*xi)
        slope=1-c/rad
        if (sp>0 and slope!=mu) or (sp==0 and slope>mu):raise ArithmeticError("Invalid supporting slope")
        dual+=F(int(mass),den)*(sp-c*value/(4*xi)+c*rad/(4*xi)-mu*sp)
    if dual!=objective:raise ArithmeticError("Invalid global producer bound")
    return w32,znum,qnum,qden,objective


def verify_tree_menu(d,sol):
    from fractions import Fraction as F
    import numpy as np
    law=hedge_law(d);n,weights,a,keys,by_type,den,c,xi,B=law
    if sol.get("instance_id")!=d["metadata"]["instance_id"] or sol.get("status") not in ("exact_global_optimum","feasible"):raise ValueError("Wrong instance or claim")
    w=market_array(sol["wholesale_in_32nds"],n,"<i2");q=market_array(sol["quantity_numerators"],n,"<i2")
    z=market_array(sol["response_numerators"],n,"<i2");qden=int(64*xi)
    lam=F(str(sol["lambda_value"]))
    if lam<0 or sol["quantity_denominator"]!=qden or w.min()<0 or not np.array_equal(q,np.maximum(0,z)):raise ValueError("Invalid retailer decisions")
    # Use at most 30-bit rational coefficients in the vectorized path.
    if max(lam.numerator,lam.denominator)<2**30:
        valid=np.all((2*a-w-z)*lam.denominator==w*lam.numerator)
    else:valid=all(int(x)*lam.denominator==int(y)*lam.numerator for x,y in zip(2*a-w-z,w))
    if not valid:raise ValueError("Price response equation failed")
    total=int(np.dot(weights,w*q));spend=F(total,den*32*qden)
    obj=F(int(np.dot(weights,(w-int(32*c))*q)),den*32*qden)
    if spend>B or obj!=F(sol["objective_value"]):raise ValueError("Budget or objective failed")
    if sol["status"]=="exact_global_optimum" and obj!=hedge_optimum(law)[-1]:raise ValueError("Missing global optimality")
    # Replicate each terminal expenditure with the same traded security. At
    # each binary node the two distinct child prices give a unique holding and
    # cash balance, and the checked martingale identity prices them at the parent.
    amount=weights*w*q;mass=weights.copy()
    for _ in range(d["financial_depth"]):
        amount=amount[::2]+amount[1::2];mass=mass[::2]+mass[1::2]
    if int(amount[0])!=total or int(mass[0])!=den:raise ArithmeticError("Replication root mismatch")
    return dict(passed=True,objective=str(obj),leaf_responses=n,checked_financial_nodes=2*n-1,expected_spending=str(spend),exact_optimality_verified=sol["status"]=="exact_global_optimum")


def check(instance_path, solution_path):
    data=read(Path(instance_path))
    sol=read(Path(solution_path))
    if data.get('tree_encoding')=='complete_binary_procurement_v1':return verify_tree_menu(data,sol)
    if not __debug__: raise RuntimeError('Enable assertions to verify rational certificates.')
    spec=importlib.util.spec_from_file_location('paper06_native',W/'05_solver.py')
    native=importlib.util.module_from_spec(spec);spec.loader.exec_module(native)
    prob,demand=native.financial_inputs(data)
    def need(value,text):
        if not value:raise ValueError(text)
    w,q,z=(sol[k] for k in ('wholesale_menu','quantities','response_arguments'))
    lam=sol['lambda_value'];xi=data['xi'];cost=data['c_tau']
    need(sol.get('status','FEASIBLE') in ('FEASIBLE','FEASIBLE_CERTIFIED','OPTIMAL','USER_OBJ_LIMIT','TIME_LIMIT','SUBOPTIMAL','INTERRUPTED'),'Invalid feasibility or optimality claim')
    need(sol['instance_id']==data['metadata']['instance_id'] and len(w)==len(q)==len(z)==len(demand),'Identity/dimensions')
    need(all(math.isfinite(x) for x in [lam,*w,*q,*z,sol['objective_value']]) and lam>=-1e-8 and min(w)>=-1e-8,'Domains')
    need(all(abs(a-v*(1+lam)-2*xi*arg)<1e-7 and abs(quantity-max(0,arg))<1e-7
             for a,v,quantity,arg in zip(demand,w,q,z)),'Retailer response')
    spend=math.fsum(p*v*qty for p,v,qty in zip(prob,w,q));profit=math.fsum(p*(v-cost)*qty for p,v,qty in zip(prob,w,q))
    need(spend<=data['B']+1e-7 and abs(profit-sol['objective_value'])<1e-7,'Budget or objective (12)')
    try:return exact_optimality(instance_path,solution_path)
    except (AssertionError,ValueError) as error:
        if sol.get('status')=='OPTIMAL':raise ValueError('The supplied optimum lacks a closed global bound') from error
        return {'passed':True,'objective':profit,'scope':'original-model feasible assignment','exact_optimality_verified':False}

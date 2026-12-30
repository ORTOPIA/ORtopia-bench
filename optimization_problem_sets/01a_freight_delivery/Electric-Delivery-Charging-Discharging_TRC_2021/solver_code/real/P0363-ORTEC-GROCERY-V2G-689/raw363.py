from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0363-ORTEC-GROCERY-V2G-689'
ANSWER=PROJECT/'solutions'/'real'/'P0363-ORTEC-GROCERY-V2G-689'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0363'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
from pathlib import Path as P
from fractions import Fraction as F
from collections import Counter
import hashlib,json,gzip,math,sys,importlib.util,tempfile
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def dump(p,x):P(p).write_text(json.dumps(x,indent=1,ensure_ascii=False,default=str)+'\n')
ip=INPUT;model=PROJECT/'mathematical_model.tex';np=ip.with_name('native-model.json.gz')
assert sha(ip)=='5fe157136799da8a01b7ab576a14d0a9383b40e958cb09def7b73d2eb9309d5b'
assert sha(model)=='1143551ca6d725c43d5a75b19aa3c8382ffc56684f75ec1659d8aad454d1fd76'
assert sha(np)=='2bdf1500e66d70ad585261f7d2c53bebc88b3f68268b1f8a7a54d979f7015623'
x=rd(ip); m=json.loads(gzip.decompress(np.read_bytes()))['model_data']
C=m['V_c'];n=len(C);end=m['destination'];nas=[0]+C+[end];K=m['K'];ratio=F(x['traction_kw'])/F(x['battery_exchange_kw'])
assert (n,end,K,len(m['T']))==(689,697,40,50) and not x['V_s']
dt=m['delta'];cost=F(x['night_usd_per_kwh'])*F(x['buy_meter_kw'])/3600
assert abs(float(cost)-m['P_night'])<1e-12 and F(m['B'])*F(x['battery_exchange_kw'])/3600==F(x['usable_kwh'])
for a in nas[:-1]:
    for b in nas[1:]:
        assert abs(m['t'][str(a)][str(b)]*float(ratio)-m['f'][str(a)][str(b)])<1e-7
assert min(m['P_re'].values())>=dt*float(cost)-1e-10 and max(m['P_dis'].values())<dt*float(cost)
y=rd(RESULT);d=y['decisions'];edges=[{}for _ in range(K)]
for k,v in d.items():
    if k.startswith('x[') and v:
        i,j,w=map(int,k[2:-1].split(','));edges[w-1][i]=j
start=[]
for arcs in edges:
    r=[];i=0
    while i!=end:
        i=arcs.pop(i)
        if i!=end:r.append(i)
    assert not arcs
    start.append(r)
def value(r):
    return sum(m['t'][str(i)][str(j)]for i,j in zip([0]+r,r+[end]))
def check(routes,tag):
    assert len(routes)==K and sorted(i for r in routes for i in r)==sorted(C)
    sol={};price=0
    for k,r in enumerate(routes,1):
        path=[0]+r+[end];time=0;load=m['Q'];state=F(m['B'])
        for j in nas:
            sol[f'tau[{j},{k}]']=m['e'][str(j)];sol[f'b[{j},{k}]']=0;sol[f'u[{j},{k}]']=0
        for j in [0,end]:
            for t in m['T']:
                for lbl in 'rd':sol[f'{lbl}[{j},{t},{k}]']=0
        for i,j in zip(path,path[1:]):
            assert m['e'][str(i)]<=time<=m['l'][str(i)]<=len(m['T'])*m['delta'] and load>=0 and state>=0
            sol[f'x[{i},{j},{k}]']=1
            sol[f'tau[{i},{k}]']=time;sol[f'b[{i},{k}]']=str(state/60);sol[f'u[{i},{k}]']=load
            t=m['t'][str(i)][str(j)]
            time=max(m['e'][str(j)],time+m['s'][str(i)]+t)
            load-=m['q'][str(i)];state-=ratio*t
        assert time<=m['l'][str(end)] and state>=0 and load>=0
        sol[f'tau[{end},{k}]']=time;sol[f'b[{end},{k}]']=str(state/60);sol[f'u[{end},{k}]']=load
        price+=cost*(m['B']-state)
    packet=dict(problem_id='P0363',instance_id=x['case_id'],instance_sha256=sha(ip),decisions=sol)
    out=P(tag+'.json');dump(out,packet)
    chpath=PROJECT/'feasibility_checker'/'empirical.py'
    spec=importlib.util.spec_from_file_location('ch',chpath);ch=importlib.util.module_from_spec(spec);spec.loader.exec_module(ch)
    with tempfile.TemporaryDirectory(dir='.')as td:verify=ch.check('P0363',ip,out,P(td))
    assert verify['passed'] and abs(verify['value']-float(price))<1e-7,verify
    log=dict(sha_input=sha(ip),sha_model=sha(model),checker_sha256=sha(chpath),solution_sha256=sha(out),objective=float(price),exact=str(price),travel_seconds=sum(map(value,routes)),prior=y['benchmark']['value'],receipt=verify,customers=n,periods=len(m['T']),trucks=K,charging_stations=0,trade='no daytime trade',minimum_extra_buy=float(min(m['P_re'].values())-cost*dt),minimum_extra_export=float(cost*dt-max(m['P_dis'].values())))
    dump(tag+'-check.json',log)
    print(log)

if __name__=='__main__':
    routes=[list(map(int,s.split())) for s in P(sys.argv[1]).read_text().splitlines()] if len(sys.argv)>1 else start
    check(routes,'candidate')

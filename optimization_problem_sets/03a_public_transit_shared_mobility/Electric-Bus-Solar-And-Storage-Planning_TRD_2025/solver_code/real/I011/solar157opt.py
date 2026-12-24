"""Reoptimize each scenario and all bus charges jointly on fixed duties."""
import sys,json,hashlib,math
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from fractions import Fraction as Q
def optimize(c,old,power=300):
    T=c["trips"];H=c["H"];dw=c["road_Wh"];hi=c["upper_bus_Wh"];lo=c["lower_bus_Wh"]
    rr=[];cc=[];vv=[];rhs=[];eq=[];obj=[];ub=[]
    def var(cost=0.,limit=None):
        obj.append(cost);ub.append((0.,limit));return len(obj)-1
    def row(items,b=0.,exact=False):
        for j,a in items:rr.append(len(rhs));cc.append(j);vv.append(a)
        rhs.append(b);eq.append(exact)
    pvf=float(Q(c["PVF"]));eta=float(Q(c["storage_efficiency"]));prof=c["charger_profile_kW"].index(power)
    R=old["routes"];act=np.full((3,H),-1,int);sites={}
    for path in R:
        for j,r in enumerate(path):
            i=r["trip"];site=T[i]["dest"] if j<len(path)-1 else 0
            sites[i]=site
            for t,a in r["minute_Wh"]:
                assert act[site,t]==-1;act[site,t]=i
    blocks=[];assets=[];schedule=[[]for i in T];energy=[]
    for site in range(3):
        pv=var(c["solar_EUR_kWp"]*pvf,998);bat=var(c["storage_EUR_kWh"]*pvf,998)
        assets.append((pv,bat))
        br=sorted(set(range(0,H+1,10))|set((np.flatnonzero(np.diff(act[site]))+1).tolist()))
        prev=[None]*3
        for a,b in zip(br,br[1:]):
            i=act[site,a];dt=(b-a)/60.;x=None
            if i>=0:
                x=var(0.,min(power,c["bus_charge_W"]/1000.))
                schedule[i].append((x,a,b))
            for w in range(3):
                gen=c["solar_J_cm2_tenths"][w][a//10]*17/12000.
                op=var() if i>=0 and gen>0 else None
                ch=var() if gen>0 else None
                dis=var() if i>=0 else None
                grid=var(c["tariff_microEUR_kWh"][a//60]*dt/3.e6) if i>=0 else None
                E=var()
                nz=lambda pairs:[(k,v)for k,v in pairs if k is not None]
                if ch is not None:
                    row(nz([(op,1.),(ch,1.),(pv,-gen)]))
                    row([(ch,1.),(bat,-.5)])
                if i>=0:
                    row(nz([(x,1.),(op,-1.),(dis,-1.),(grid,-1.)]),0.,True)
                    row([(dis,1.),(bat,-.5)])
                row(nz([(E,1.),(ch,-eta*dt),(dis,dt/eta)]+([(bat,-.5)]if prev[w] is None else [(prev[w],-1.)])),0.,True)
                row([(E,1.),(bat,-.9)])
                row([(E,-1.),(bat,.1)])
                prev[w]=E
                energy.append((site,w,a,b,ch,dis))
        for e in prev:row([(e,-1.),(bat,.5)])
    for path in R:
        start=path[0]["trip"];spent=dw[0][T[start]["origin"]];before=[]
        for j,r in enumerate(path):
            i=r["trip"];spent+=T[i]["energy_Wh"]
            if j==len(path)-1:spent+=dw[T[i]["dest"]][0]
            row([(x,-v)for x,v in before],(hi-lo-spent)/1000.)
            before.extend((x,(b-a)/60.)for x,a,b in schedule[i])
            row(before,spent/1000.,j==len(path)-1)
            if j<len(path)-1:
                k=path[j+1]["trip"];spent+=dw[T[i]["dest"]][T[k]["origin"]]
    M=coo_matrix((vv,(rr,cc)),shape=(len(rhs),len(obj))).tocsr();e=np.array(eq);h=np.array(rhs)
    res=linprog(obj,M[~e],h[~e],M[e],h[e],bounds=ub,method="highs-ds",options={"threads":1,"time_limit":45})
    if not res.success:raise RuntimeError(res.message)
    print("Relaxed dispatch",res.fun+(len(R)*c["bus_EUR"]+3*c["charger_cost_EUR"][prof])*pvf,flush=True)
    V=res.x
    d=dict(charger_kW=power,charger_count=[1,1,1],routes=[])
    demand=np.zeros((3,H),int)
    for path in R:
        rows=[];acc=0.;last=0
        q=hi-dw[0][T[path[0]["trip"]]["origin"]]
        for j,r in enumerate(path):
            i=r["trip"];q-=T[i]["energy_Wh"]
            charge=[];record=dict(trip=i,q_Wh=q,minute_Wh=charge);rows.append(record)
            if j==len(path)-1:q-=dw[T[i]["dest"]][0];record["q_d_Wh"]=q
            for x,a,b in schedule[i]:
                for m in range(a,b):
                    acc+=V[x]*1000/60;z=round(acc)-last;last+=z
                    if not z:continue
                    charge.append([m,z]);q+=z;demand[sites[i],m]+=60*z
            if j<len(path)-1:q-=dw[T[i]["dest"]][T[path[j+1]["trip"]]["origin"]]
        assert q==hi
        d["routes"].append(rows)
    choices=[[math.ceil(V[x]-1.e-7)+1,math.ceil(V[y]-1.e-7)+1] for x,y in assets]
    print("Sizing",choices,flush=True)
    storage=[[[] for _ in range(3)]for _ in range(3)]
    for site,w,a,b,ch,dis in energy:
        pv,bat=choices[site]
        net=(V[ch] if ch is not None else 0.)*eta-(V[dis] if dis is not None else 0.)/eta
        available=pv*1000*c["solar_J_cm2_tenths"][w][a//10]*17//12000
        charging=min(available,math.ceil(1000*max(0.,net)/eta))
        discharging=math.floor(1000*max(0.,-net)*eta)
        for minute in range(a,b):
            D=int(demand[site,minute]);release=discharging
            direct=min(max(0,D-release),available-charging)
            grid=max(0,D-release-direct)
            if direct+charging+release+grid:storage[site][w].append([minute,direct,charging,release,grid])
    d["scenario_energy_W"]=storage;d["PV_BES_kW_kWh"]=choices
    return d
def run(instance,seed,output):
    raw=Path(instance).read_bytes();c=json.loads(raw);old=json.loads(Path(seed).read_bytes())
    assert hashlib.sha256(raw).hexdigest()==old["instance_sha256"]=="5f2327b2a72f5023dca8737cc294ca4e5765ad029ea25a0eb58c090c82ac3688"
    old["decisions"]=optimize(c,old["decisions"])
    Path(output).write_text(json.dumps(old,separators=(",",":")))
if __name__=="__main__":run(*sys.argv[1:])

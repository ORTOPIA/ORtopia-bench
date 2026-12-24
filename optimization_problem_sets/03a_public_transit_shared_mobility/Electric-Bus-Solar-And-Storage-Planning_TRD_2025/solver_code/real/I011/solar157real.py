"""Recover P0173 empirical schedule on the published grid and common charger.
Use kWh / kW from the historical record only to propose actions. Recalculate
all integer Wh bus states and the three-scenario recourse before replay.
"""
from pathlib import Path
from fractions import Fraction as Q
import json,hashlib,math,sys
import numpy as np
RD=lambda p:json.loads(Path(p).read_bytes())
def recover(c,s):
    N=len(c["trips"]);H=c["H"];T=c["trips"];dw=c["road_Wh"];tw=c["road_minutes"]
    nxt={};charges=[[] for i in T];starts=[]
    for key,v in s.items():
        if abs(v)<1.e-7:continue
        name=key.split("[")[0]
        if name not in ("x","pTerm","pDep","start"):continue
        idx=list(map(int,key[len(name)+1:-1].split(",")))
        i=idx[0]
        if name=="x":nxt[i]=idx[1]
        if name=="start":starts.append(i)
        if name=="pTerm":charges[i].append((idx[2],v*1000./60.))
        if name=="pDep":charges[i].append((idx[1],v*1000./60.))
    routes=[];occ=np.zeros((3,H),int);demand=np.zeros_like(occ)
    for i in starts:
        path=[];total=0.;old=0
        q=c["upper_bus_Wh"]-dw[0][T[i]["origin"]]-T[i]["energy_Wh"]
        while True:
            row={"trip":i,"q_Wh":q,"minute_Wh":[]};path.append(row)
            site=T[i]["dest"] if i in nxt else 0
            for m,y in sorted(charges[i]):
                total+=y;z=round(total)-old;old+=z
                if not z:continue
                assert 0<z<=4500
                row["minute_Wh"].append([m,z]);q+=z
                occ[site,m]+=1;demand[site,m]+=60*z
            if i not in nxt:
                row["q_d_Wh"]=row["q_Wh"]-dw[T[i]["dest"]][0]
                assert q-dw[T[i]["dest"]][0]==c["upper_bus_Wh"]
                break
            j=nxt[i];q-=dw[site][T[j]["origin"]]+T[j]["energy_Wh"];i=j
        routes.append(path)
    d={"charger_kW":300,"charger_count":occ.max(axis=1).tolist(),"routes":routes}
    return d,demand

def dispatch(c,s,demand):
    all_rows=[];assets=[]
    for b,leaf in enumerate(c["leaves"]):
        i=leaf["bus"];pv=math.ceil(s[f"PVcapacity[{i}]"])+1;bes=math.ceil(s[f"BEScapacity[{i}]"])+1
        assets.append([pv,bes]);scenarios=[]
        for w in range(len(c["scenario_dates"])):
            rows=[];e=500*bes
            for t in range(c["H"]):
                avail=1000*pv*c["solar_J_cm2_tenths"][w][t//10]*17//12000
                ch=min(avail,math.ceil(1000*s.get(f"BEScharge[{w},{i},{t}]",0)-1.e-8))
                dis=math.floor(1000*s.get(f"BESdischarge[{w},{i},{t}]",0)+1.e-8)
                assert not ch*dis
                e+=.95*ch/60-dis/.95/60
                assert 100*bes<=e<=900*bes,(b,t,e)
                load=int(demand[b,t]);solar=min(avail-ch,max(0,load-dis));grid=max(0,load-dis-solar)
                if ch+dis+solar+grid:rows.append([t,solar,ch,dis,grid])
            assert e>=500*bes-1.e-6,(b,w,e,500*bes)
            scenarios.append(rows)
        all_rows.append(scenarios)
    return {"PV_BES_kW_kWh":assets,"scenario_energy_W":all_rows}

def create(instance,original,target):
    raw=Path(instance).read_bytes();c=json.loads(raw)
    sha=hashlib.sha256(raw).hexdigest();assert sha=="5f2327b2a72f5023dca8737cc294ca4e5765ad029ea25a0eb58c090c82ac3688"
    packet=RD(original);assert packet["instance_sha256"]==sha
    s={k:v for k,v in packet["decisions"].items() if abs(v)>1.e-7}
    d,demand=recover(c,s)
    d.update(dispatch(c,s,demand))
    result=dict(problem_id="P0173",instance_id="I011",schema_version="benchmark.template.v1",instance_sha256=sha,decisions=d)
    Path(target).write_text(json.dumps(result,separators=(",",":")))
    return result
if __name__=="__main__":create(*sys.argv[1:])

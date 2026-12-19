"""Input-only generator. Seeded independently of the solver and output files."""
import random


def _input_template(index):
    """Return a new copy of the model inputs for this draw."""
    import base64
    import json
    import lzma
    return json.loads(lzma.decompress(base64.b85decode(_INPUTS[index])))


def build(base,n,r):
    raw=_input_template(1)
    hubs=raw["nodes"];edges=raw["edges"];endpoints=[x["id"] for x in hubs]
    for i in range(n):
        label=f"waypoint{i}";a,b=r.sample(endpoints,2)
        hubs.append(dict(id=label,type="waypoint",has_charging_station=True,num_chargers=1,coordinates={"x":r.randrange(15),"y":r.randrange(15)}))
        for start,finish in [(a,label),(label,a),(b,label),(label,b)]:
            delta=r.randint(1,3)
            edges.append(dict(**{"from":start,"to":finish},travel_time_empty=delta,travel_time_loaded=delta,
                        energy_consumption_empty=r.randint(3,11),energy_consumption_loaded=r.randint(7,15),distance=r.uniform(2,6),travel_time=delta))
    for v in raw["vehicles"]:v["initial_energy"]*=r.uniform(.65,.95)
    return raw

def generate(seed, scale="large"):
    r=random.Random(seed)
    n,m=dict(small=(1,2),medium=(4,9),large=(8,500))[scale]
    d=build(None,n,r)
    H=180 if m<100 else 540
    trucks=[]; products=[]
    for i in range(m):
        for j in (0,1):
            v=d['vehicles'][j]
            trucks.append(dict(v,id=f"v{i}_{j}",initial_energy=r.uniform(42,100),
                          available_from=r.randrange(H//5),driver_shift_end=H))
            if i%2==0:
                z=d['transport_demands'][j]
                p,q=z['origin'],z['destination']
                if r.random()<.4:p,q=q,p
                products.append(dict(z,id=f"d{i}_{j}",origin=p,destination=q,quantity=r.randint(2,4),
                           expected_delivery_time=r.randrange(12,H//2),penalty_per_time_unit=r.randint(6,25)))
    for node in d['nodes']:
        node['num_chargers']=max(1,m//25+node['num_chargers'])
    tariff=d['time_of_use_factors']
    d.update(vehicles=trucks,transport_demands=products,time_horizon=H,
             time_of_use_factors={str(t):tariff[str(t%30)] for t in range(H+1)})
    return d,{}

# Input parameters only, stored as LZMA-compressed UTF-8 JSON.
_INPUTS = {
    1: (
        b"{Wp48S^xk9=GL@E0stWa761SMbT8$j;0wqD$6WwDh>8be`|FS|()|QpFzCwI^6JO~8CnYRhZtm__N7!=b4oPmr2bNt^#OFLkcWIc"
        b"zGHje1a$H6@g2baNBT6v3&Tc2D#4jttTY(Ewk;GaM;?Tj>1%SR^;!Azq_!QO!%egR=S4O^roNH^><FPM#>Zum;7uI?Z^Zj1lq61y"
        b"jPCs01)V)2y<^kdvTa7B&i^mEb0I;sPJm;|<lfoSeApk)G(>n_LV^$LLiMbMa#?JCzMiA^a_&u=wM~LxSiVv4&qGupX}WJnTGPUs"
        b"5XSOs(T)A(9R)gNa_A>@Ke?}ov#y;)lOB@*C>fRz=Ai%@TGo^EPMciANPG;phqrf0&a)b-V8kV{|E(>E=o^Euoo#puSpCc{2Y*+J"
        b"TS<jSLLtZzIO#uovMvaTq5?WMM|$uH=)S!O-C^0cup{phkgPVG=CG9Wz)dH0Q)f68n;GNX1#*ex7V-17onjN)1y7+RSg@@c=XQon"
        b"x?#{-O#<+UlWBi~ynj(AEVIEae*2Tujm=}U|Hlb*?s7lbnp)5`y_ZbkuBmY}zqQgJj@%_urJ7`fWZ_1$;y+y5JaNx6Mfv5r#~Br)"
        b"VD(`L_dfizj2`(@_pSMJ^+UJ*U?}2Ww!y?ojcT4UcIyeWqog$YB@`hM$#6hiy@wyeaSG-lVo1O*;x5}BFXPHetfZfFr;lgB1bc3c"
        b"E9IKXg9x*HbhCi>x9iQ2ba#E?^ipAv*>f?LW(VDr)+3b8rWd=y_T$Xy@r1T=uJnW7v!k%QLE6T2G0%l(kWy-=QzpKm2e19_x_IAf"
        b")hYHxvB|A|Z9TI`lheI#O*Qya>cl*FuG#dNMLe8%3O<3GBlYe@{W1NoIMrf8$9+66T32_Dbm1lg@;UOQm%el^fym99RP^veI4p6C"
        b";}$F??Uq^9;J-bUTfx*Ef?CJwJktqCtN3<tCdZol_v$VjlB`*LQxdFGySc@zkNVWk-d<9J+8vp@nheB=9}QXon3NRnz}-*MQb?%j"
        b"UyUc;=<mPm!c4IFL<WWStdA#{WUu@?jZ`0bMx@*<|9$5W?X?hRra`sE03zv@#zZj(Fnz@X*mCUhkLD&DS0{71`yZP|HZyj-n|A9r"
        b"0>l$0rmJ#Fn1#i-+Ds-4tDle%{)i6MsefBTXWSR3)f>b~`0wS26hPOV13xslhmg>me42$@Ie{e$!;&5dC)<0Iz*F$MqpEM1@CQCa"
        b"xnN%Q54Lms>=;pA06zGM_Y!hHsx5!-hLVNz_H&U7a?SDQ*8l(j_ZM@itcxf000H9%$rk_sn01NsvBYQl0ssI200dcD"
    ),
}


PROBLEM = "P0163"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])

"""Input-only generator. Seeded independently of the solver and output files."""
import random


def _input_template(index):
    """Return a new copy of the model inputs for this draw."""
    import base64
    import json
    import lzma
    return json.loads(lzma.decompress(base64.b85decode(_INPUTS[index])))


def generate(seed, scale="large"):
    r=random.Random(seed)
    x=_input_template(2)
    d=x["completed_model_data"]
    n,k,m=dict(small=(4,2,7),medium=(6,4,18),large=(10,8,54))[scale]
    V=list(range(n))
    import math
    xy=[[round(r.uniform(0,18),2) for _ in range(2)] for i in V]
    rt={f"{i}_{j}":round(max(1,math.dist(xy[i],xy[j])/5),1) for i in V for j in V if i!=j}
    e={key:round(t*r.uniform(1.45,2.15),2) for key,t in rt.items()}
    pax=[]
    for i in range(m):
        o,t=r.sample(V,2)
        if i<2:o,t=0,1
        a=r.randrange(150)/10
        f=r.randint(32,91)
        pax.append(dict(op_a=o,dp_a=t,dt_a=a,latest_dep=a+r.randint(6,10),
                     q_a=r.randint(1,4),fd=f,p_a=r.randint(10,40),so_a=i%2,fs=.75*f))
    hubs=max(2,n//3)
    pads={str(i):(k if i==0 else r.randint(1,max(2,k//2))) for i in V}
    d.update(nodes=V,vehicles=list(range(k)),passengers=pax,base=[0]*k,route_slots=n,
        flight_minutes=rt,energy=e,cost={q:t*r.uniform(1.4,2.) for q,t in rt.items()},
        vertiports=V[:hubs],vertistops=V[hubs:],pad_capacity=pads,corridor_capacity=r.randint(1,max(1,k//3)),seed=seed)
    x.update(coords=xy,rt=rt,e=e,A=[{q:z for q,z in p.items() if q not in ('so_a','fs')} for p in pax],
             repair_provenance={'source':'synthetic geography and market, ten-minute turnaround'},
             **{'|A|':m,'|N|':k,'|M|':n,'|V|':n})
    return x,{}

# Input parameters only, stored as LZMA-compressed UTF-8 JSON.
_INPUTS = {
    2: (
        b"{Wp48S^xk9=GL@E0stWa761SMbT8$j;1Amb%Uu9Hh>8be`|FS|(yHDVCjRKi*|7B}Bq_kwm6qN!ZLq54WkK2SUDeBAG|825YTcvz"
        b"Gja|@EHJIs*-J3FyS0>hCGSatESp#-3j<UimvWvaYHRE<xFNwMX0hYgps2;ni6x^B08cp&JMQqF+ZbK|sfhD`gub>=-!gyf7f_@V"
        b"PY~NH_j@_|c;G5fZfC4+z`2NJ11oK9Ne5K16>Mlyhh{d`LKgKc9JcXv-Pz>w<l^hspm^e5y4X#iI3CmI5c(ARw9N4<KZH%~9>JJ;"
        b"Y9$F&0VC?<FiGS$doXK~@&yWX^HgihD#Hz*SKRPe;}KqUJ-zt<31aD)H~!O3ieB>xAR=0vav`k}2U&Y(MmSsD@=C>6($?qz-zM4C"
        b"J9&HixYZWTvi_7pKrdmOLjLQiCj+^ej^XNDG&VI`4MvS2BFZDp)B0O$g!CVViz-=enHG{yf;JhiE>}*etaa<TTspO}@(+8!nv%<$"
        b"a@qKe15m6`fJuy;_2kK->yW?NhQ!^-CEfUjdNa;Q46n^J^`zioXaz^}y8=K8Xh=5;F`z@4$F8l%lVd?=s7DZ7_=nq|?3Lc|);Pe!"
        b"F^y9hh#VvTGU{b25(S!KjAV`Q7W6^;@mbe-EMm6OD%0Fe6_e5!y_!XXcoqI)w=lFCW(JIIEebU`w>WM2snZ%9DF}YPxc)(m=?#U*"
        b"zs{u7Vjkku>7rpy(#2pMZ3wzLt`ZdtRCn06Xx602h(*MYN;+c<#PS#WLhF4+LvBb+k8L~?-rlO&6Y~zb34j1uzWi1af)AZ$R=#wi"
        b">aM7ym=xvkVQf6l;duGC9Gt5rL{PU6Ann16jz3GId`LaD08FS)_;)bZGCZBY{wQvI61~RO*NS#l!%I-Vp6MBE2>3z2>{C^FlaBkx"
        b"xf{fSjGh*`25;lpJA9QO<YpUhv#Mm&zh~8Fbv#t}Ezibb_m{g2SNh|R)jS62wH!0OLkC7F;X|y^A`8c^+vhtRRE9kBQgrBC$yc2@"
        b"E_O`xbn-7rE|YwzEP<=Q@5fH+K_^M=D50>n&acQF^v!ac`jqgXL<h9pvKP}exV-`y0Rdmi-#1>(fEp!}&)uWu@#7Z@%6Q#Opp%Ck"
        b"^*?9THn!T=Suw4)o7a?C_7&|ZAKEbWRw}?)F3(Z2-N8(jX@HJ?T!lKf{I|WU@Z85Z#BVz}^(LvW73R;FJtm}>@jpNj!;(q*ai0}*"
        b"WdIxv<G2X{VuLnZ{=fUI&kIN+V4pmR=1!r>(-}3z6C5%$u?-@Hw$la0suRUI>}RLm%&&hF8-D{US9va)x(sMr8cP*AnOWAXv-*Bz"
        b"<rYhk^}@XL5lwL$<_Nb+nMc!9-*Z8NQM5m4PY;?+j`efF_CU-(#Q$1}OBJv_8jyqB%RK%AW0zXcWFr%g6CF=0BT61ZGwaX9*0ViQ"
        b"$f0q*rgWiAMhGxaoy(P=#vkMMOI*C}75l+1`1+%0XUzyWizD|cE!w<Xu_E<okA5<QgX_pZZ#bD-`t>&iz0u5Rjy0aHA00^MW01Ac"
        b"YdVnqc2Sor;{|Tqw3=6nwsnh<k6&Ny32#Zp#$s!YHyQ`eaUhSPsn-3aJ3xC4C;z4zN2x<81ONa4DLfpA%yk>`00HL-+#dh{`hWbs"
        b"vBYQl0ssI200dcD"
    ),
}


PROBLEM = "P0161"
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

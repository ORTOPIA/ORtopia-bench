"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='I011' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'I011') != 'I011':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (FileNotFoundError) as exc:
        return {"passed": None, "category": "missing_artifact", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical decision constraints",
            "optimality_checked": False, "value": score}


from collections import Counter,defaultdict
from fractions import Fraction
import cmath
def evaluate(j,sol):
    B={r["id"]:r for r in j["buses"]};G={r["id"]:r for r in j["generators"]};A={r["id"]:r for r in j["branches"]}
    def exact_index(rows,expected,cols):
        out={}
        for key,*v in rows:
            assert key not in out and key in expected and len(v)==cols and all(math.isfinite(x) for x in v)
            out[key]=v
        assert out.keys()==expected.keys()
        return out
    V=exact_index(sol["bus"],B,3); X=exact_index(sol["gen"],G,2); E=exact_index(sol["branch"],A,29)
    nchecks=Counter();worst=defaultdict(float)
    def test(fam,kind,residual):
        assert math.isfinite(residual)
        nchecks[kind]+=1
        worst[fam]=max(worst[fam],residual,0.)
    def eq(name,x,y,kind="linear"):
        test(name,kind,abs(x-y))
    def le(name,x,y,kind="linear"):
        test(name,kind,x-y)
    def box(name,x,lo,hi,kind="scalar_variable_bounds"):
        le(name,lo,x,kind);le(name,x,hi,kind)
    def ceq(name,x,y):
        eq(name,x.real,y.real);eq(name,x.imag,y.imag)
    net=defaultdict(complex);inc=defaultdict(list)
    for i,b in B.items():
        v,t,w=V[i];lo,hi=b["vmin"],b["vmax"]
        box("v_bounds",v,lo,hi)
        le("w_square_lower",v*v,w,"quadratic");le("w_secant",w,(lo+hi)*v-lo*hi)
        if b["ref"]:eq("reference_angle",t,0.)
        net[i]=-complex(*b["demand_pq"])-complex(*b["shunt_conjugate"])*w
    for k,g in G.items():
        p,q=X[k]
        box("gen_P",p,g["pmin"],g["pmax"]);box("gen_Q",q,g["qmin"],g["qmax"])
        net[g["bus"]]+=complex(p,q)
    for key,a in A.items():
        i,k=a["from"],a["to"];vi,ti,wi=V[i];vj,tj,wj=V[k]
        z,th,p,q,r,o,uz,vz,c,s,wr,wx,ell,*lamb=E[key]
        lc=lamb[:8];ls=lamb[8:]
        assert z in (0,1)
        nchecks["integrality"]+=1
        inc[i].append(z);inc[k].append(z)
        sf,st,W=complex(p,q),complex(r,o),complex(wr,wx)
        net[i]-=sf;net[k]-=st
        T=complex(*a["tap_complex"]);y=complex(*a["y_series"])
        yc=complex(*a["y_charge_from"]);yt=complex(*a["y_charge_to"])
        T2=abs(T)**2
        vli,vui=B[i]["vmin"],B[i]["vmax"];vlj,vuj=B[k]["vmin"],B[k]["vmax"]
        low,high=a["angle_rad"];big=j["theta_M"]
        eq("angle_identity",th,ti-tj)
        box("switch_angle",th,low*z-big*(1-z),high*z+big*(1-z),"linear")
        le("thermal_from",abs(sf)**2,(a["smax_pu"]*z)**2,"quadratic")
        le("thermal_to",abs(st)**2,(a["smax_pu"]*z)**2,"quadratic")
        ceq("sending_flow",sf,(y+yc).conjugate()*uz/T2-y.conjugate()*W/T)
        ceq("receiving_flow",st,(y+yt).conjugate()*vz-y.conjugate()*W.conjugate()/T.conjugate())
        for vv,wl,l,h in [(uz,wi,vli,vui),(vz,wj,vlj,vuj)]:
            box("switched_w_difference",vv,wl-(1-z)*h*h,wl-(1-z)*l*l,"linear")
            box("switched_w_box",vv,l*l*z,h*h*z,"linear")
        tc,ts,tu=a["theta_c"],a["theta_s"],a["theta_u"]
        le("cos_secant",-c+tc*th,(tc*low-math.cos(low))*z+abs(tc)*big*(1-z))
        # 1-cos(theta) = 2*sin(theta/2)^2, for robust independent evaluation.
        tau=2*math.sin(tu/2)**2/(tu**2)
        le("cos_quadratic",c,z-tau*th*th+tau*big*big*(1-z),"quadratic")
        box("cos_box",c,*(u*z for u in a["cos_bounds"]),"linear")
        slope=math.cos(tu/2)
        right=(math.sin(tu/2)-slope*tu/2)*z+slope*big*(1-z)
        if high>=0:le("sine_upper",s-slope*th,right)
        if low<=0:le("sine_lower",-s+slope*th,right)
        if high<=0:le("sine_negative_secant",s-ts*th,(-ts*low+math.sin(low))*z+ts*big*(1-z))
        if low>=0:le("sine_positive_secant",-s+ts*th,(ts*low-math.sin(low))*z+ts*big*(1-z))
        box("sin_box",s,*(u*z for u in a["sin_bounds"]),"linear")
        for name,l,axis,f,wxy in [("cos",lc,a["xi_c"],c,wr),("sin",ls,a["gamma_s"],s,wx)]:
            eq("trilinear_"+name,wxy,sum(L*math.prod(vertex) for L,vertex in zip(l,axis)))
            x1,x2,x3=[sum(L*vertex[h] for L,vertex in zip(l,axis)) for h in range(3)]
            box("lambda_Vi_"+name,vi,x1+(1-z)*vli,x1+(1-z)*vui,"linear")
            box("lambda_Vj_"+name,vj,x2+(1-z)*vlj,x2+(1-z)*vuj,"linear")
            eq("lambda_coordinate_"+name,f,x3);eq("lambda_mass_"+name,sum(l),z)
            for e in l:le("lambda_nonnegative",0.,e,"scalar_variable_bounds")
        diff=[lc[n]+lc[n+1]-ls[n]-ls[n+1] for n in (0,2,4,6)]
        eq("coupled_lambdas",sum(d*t for d,t in zip(diff,(vli*vlj,vli*vuj,vui*vlj,vui*vuj))),0.)
        box("angle_tangent",wx,math.tan(low)*wr,math.tan(high)*wr,"linear")
        cv=math.cos(a["delta"]);si=vli+vui;sj=vlj+vuj
        main=si*sj*(math.cos(a["phi"])*wr+math.sin(a["phi"])*wx)
        le("lnc_upper",vui*vuj*cv*(vli*vlj-vui*vuj)*z,main-vuj*cv*si*uz-vui*cv*sj*vz)
        le("lnc_lower",vli*vlj*cv*(vui*vuj-vli*vlj)*z,main-vlj*cv*si*uz-vli*cv*sj*vz)
        le("current_cone",abs(sf)**2,wi/T2*ell,"quadratic")
        ecalc=abs(y)**2*(uz/T2+vz-2*(T.conjugate()*W).real/T2)-abs(yc)**2*uz/T2+2*(yc.real*p-yc.imag*q)
        eq("current_definition",ell,ecalc)
        le("ell_nonnegative",0.,ell,"scalar_variable_bounds")
        le("switched_ell_limit",ell,a["ell_upper"]*z)
    for v in net.values():ceq("nodal_P_Q",v,0j)
    # Price the serialized generator vector with exact decimal arithmetic.
    obj_exact=Fraction(0)
    for k,g in G.items():
        i=g["bus"]
        p=Fraction(str(X[k][0]))
        c2,c1,c0=(Fraction(str(x)) for x in g["cost_c2_c1_c0"])
        on=inc[i][0] if B[i]["zero_load_leaf"] else 1
        obj_exact+=c2*p*p+c1*p+c0*int(on)
    obj=float(obj_exact)
    tolerance=1e-6
    n=max(worst.values())
    assert n<=tolerance,(n,sorted(worst.items(),key=lambda r:-r[1])[:5])
    return obj

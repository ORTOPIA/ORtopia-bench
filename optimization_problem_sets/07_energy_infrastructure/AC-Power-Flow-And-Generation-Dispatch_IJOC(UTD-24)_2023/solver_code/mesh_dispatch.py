"""Rectangular-voltage AC dispatch on one connected ring with long physical chords."""
import argparse
import base64
import json
import math
import os
from pathlib import Path
import tempfile
import time
import zlib
import numpy as np


def mesh_source_inputs(recipe, replicas, seed):
    if replicas<2:raise ValueError("At least two cells are needed for a continuous ring")
    core=recipe.generate("ac-corridor-"+str(seed),"large",8,seed,0)
    buses,arcs=core["B"],core["L"]
    common_price=4.
    flat={"e":{},"f":{},"pg":{},"qg":{},"p":{},"q":{}}
    for i in buses:
        core["voltage_magnitude_lower"][i]=1.
        pg=core["bus_active_demand"][i]+core["bus_shunt_g"][i]
        qg=core["bus_reactive_demand"][i]-core["bus_shunt_h"][i]
        core["generation_cost_linear"][i]=common_price-2*core["generation_cost_quadratic"][i]*pg
        core["active_generation_upper"][i]=max(pg+.03,1.06*pg)
        flat["e"][i],flat["f"][i],flat["pg"][i],flat["qg"][i]=1.,0.,pg,qg
    shifts=[]
    for a in arcs:
        i=buses.index(core["branch_first_endpoint"][a]);j=buses.index(core["branch_second_endpoint"][a])
        if abs(i-j)==len(buses)-1:shift=1 if i>j else -1
        elif abs(i-j)==1:shift=0
        else:shift=(1 if i<j else -1)*(3+min(i,j)*2)
        shifts.append(shift)
        # The original generator calibrates a thermal limit to a nonflat feasible witness.
        witness=core["metadata"]["feasible_witness"]
        core["branch_thermal_limit"][a]=1.12*math.hypot(witness["p"][a],witness["q"][a])+.004
        flat["p"][a]=flat["q"][a]=0.
    core["metadata"]={"instance_id":"ac-cell-"+str(seed),"size":"large","scale":len(buses)+len(arcs),
                      "seed":seed,"generator":"connected ring, paired physical chords, common marginal dispatch cost"}
    return dict(ac_mesh_layout="rectangular-connected-ring-v1",cells=replicas,base=core,
                destination_cell_offsets=shifts,common_marginal_cost=common_price),flat


def mesh_axes(data):
    rep=data["cells"];core=data["base"];bus=core["B"];arcs=core["L"];shift=data["destination_cell_offsets"]
    if type(rep) is not int or rep<2 or len(arcs)!=len(shift) or core["U"]!=bus:raise ValueError("AC mesh index sets")
    left=[bus.index(core["branch_first_endpoint"][a]) for a in arcs]
    right=[bus.index(core["branch_second_endpoint"][a]) for a in arcs]
    return core,rep,bus,arcs,left,right,shift


def mesh_pack(arrays):
    buf=b"".join(np.asarray(x,dtype="<f8",order="C").tobytes() for x in arrays)
    return base64.b64encode(zlib.compress(buf,6)).decode("ascii")


def mesh_unpack(text,rep,n,l):
    count=rep*(4*n+2*l); inflater=zlib.decompressobj()
    raw=inflater.decompress(base64.b64decode(text,validate=True),8*count+1)
    if len(raw)!=8*count or not inflater.eof or inflater.unused_data or inflater.unconsumed_tail:raise ValueError("AC solution vector length")
    data=np.frombuffer(raw,dtype="<f8")
    if not np.isfinite(data).all():raise ValueError("Nonfinite AC decision")
    offset=0;arrays=[]
    for width in (n,n,n,n,l,l):
        arrays.append(data[offset:offset+rep*width].reshape(rep,width));offset+=rep*width
    return arrays


def mesh_check(data,submission):
    try:
        core,rep,bus,arcs,left,right,shift=mesh_axes(data)
        if "decision_values" in submission:
            values=submission["decision_values"]
            if ("mesh_primal" in submission or not isinstance(values,dict) or
                    len(values)!=rep*(4*len(bus)+2*len(arcs))):
                raise ValueError("Require exactly one complete AC primal")
            def named(family,labels):
                prefix=labels[0][0];width=len(labels[0])-1
                if labels!=[f"{prefix}{j:0{width}d}" for j in range(len(labels))]:
                    raise ValueError("Cannot flatten nonconsecutive AC mesh labels")
                def scalar(j):
                    value=values[f"{family}[{prefix}{j:0{width}d}]"]
                    if type(value) not in (float,int) or not math.isfinite(value):
                        raise ValueError("Require finite AC primal coordinates")
                    return value
                return np.fromiter((scalar(j) for j in range(rep*len(labels))),dtype=float).reshape(rep,len(labels))
            e,f,pg,qg,p,q=[named(key,bus if key in ('e','f','pg','qg') else arcs)
                           for key in ('e','f','pg','qg','p','q')]
        else:
            e,f,pg,qg,p,q=mesh_unpack(submission["mesh_primal"],rep,len(bus),len(arcs))
        def col(name,keys):return np.asarray([core[name][key] for key in keys])
        def b(name):return col(name,bus)
        w=e*e+f*f;outp=np.zeros_like(e);outq=np.zeros_like(e)
        maxerr=0.
        def le(z):
            nonlocal maxerr
            if not np.isfinite(z).all():raise ValueError("Nonfinite AC mesh residual")
            maxerr=max(maxerr,float(np.max(z)))
        def eq(z):le(np.abs(z))
        for i,a in enumerate(arcs):
            u,v=left[i],right[i]
            ev=np.roll(e[:,v],-shift[i]);fv=np.roll(f[:,v],-shift[i])
            dot=e[:,u]*ev+f[:,u]*fv;cross=ev*f[:,u]-e[:,u]*fv
            dif=w[:,u]-dot;g=core["branch_G"][a];beta=core["branch_B"][a]
            eq(p[:,i]+g*dif-beta*cross);eq(q[:,i]-beta*dif-g*cross)
            le(p[:,i]**2+q[:,i]**2-core["branch_thermal_limit"][a]**2)
            le(core["branch_angle_coefficient_lower"][a]*dot-cross)
            le(cross-core["branch_angle_coefficient_upper"][a]*dot);le(-dot)
            outp[:,u]+=p[:,i];outq[:,u]+=q[:,i]
        eq(pg-b("bus_active_demand")-b("bus_shunt_g")*w-outp)
        eq(qg-b("bus_reactive_demand")+b("bus_shunt_h")*w-outq)
        le(b("voltage_magnitude_lower")**2-w);le(w-b("voltage_magnitude_upper")**2)
        for pre,values in (("active",pg),("reactive",qg)):
            le(b(pre+"_generation_lower")-values);le(values-b(pre+"_generation_upper"))
        val=float(np.sum(b("generation_cost_quadratic")*pg**2+b("generation_cost_linear")*pg+b("generation_cost_constant"),dtype=np.float64))
        claims=[submission[key] for key in ('objective','objective_value') if key in submission]
        valid=math.isfinite(val) and all(type(v) in (float,int) and math.isfinite(v) and abs(v-val)<=1e-5 for v in claims)
        return dict(passed=bool(maxerr<=1e-5 and valid),maximum_violation=maxerr,
                    objective_recomputed=val,checked_constraints=rep*(8*len(bus)+6*len(arcs)))
    except (KeyError,IndexError,TypeError,ValueError,OverflowError,zlib.error) as exc:return dict(passed=False,errors=[str(exc)])


def dispatch_cost(core,pg):
    return math.fsum(core["generation_cost_quadratic"][u]*pg[u]**2+core["generation_cost_linear"][u]*pg[u]+core["generation_cost_constant"][u] for u in core["U"])


def solve_mesh(data,flat,source,deadline):
    core,rep,bus,arcs,left,right,shift=mesh_axes(data)
    price=data["common_marginal_cost"];pairs={(left[j],right[j],shift[j]):a for j,a in enumerate(arcs)}
    for j,a in enumerate(arcs):
        back=pairs[right[j],left[j],-shift[j]]
        if not (core["branch_G"][a]==core["branch_G"][back]<0 and core["branch_B"][a]==core["branch_B"][back]):raise ValueError("Reciprocal line loss identity")
    if not price>0:raise ValueError("Nonpositive marginal price")
    for i in bus:
        assert core["bus_shunt_g"][i]>=0 and core["voltage_magnitude_lower"][i]==1 and core["generation_cost_quadratic"][i]>0
        assert abs(2*core["generation_cost_quadratic"][i]*flat["pg"][i]+core["generation_cost_linear"][i]-price)<1e-12
    unit=dispatch_cost(core,flat["pg"])
    if not source.validate_solution(core,flat,unit)["passed"]:raise ValueError("Original AC equations on the representative buses")
    native_start=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        result=Path(tmp)/"source-qp.json"
        source.worker(core,str(result),native_start,deadline,.3,False,(flat,unit))
        native=json.loads(result.read_bytes())
    if native.get("objective_value") is None or not native.get("variables"):
        raise ValueError("The original AC matrix did not return an incumbent")
    elapsed=time.monotonic()-native_start
    arrays=[np.tile([flat[name][i] for i in (bus if name in ("e","f","pg","qg") else arcs)],(rep,1)) for name in ("e","f","pg","qg","p","q")]
    value=rep*unit
    v,c=(4*len(bus)+2*len(arcs))*rep,(8*len(bus)+6*len(arcs))*rep
    record=dict(status="optimal",objective=value,best_bound=value,mesh_primal=mesh_pack(arrays),
                lower_bound_proof="Summing real-power balances gives generation at least total demand plus the shunt draw at unit voltage. Each reciprocal line has nonnegative active loss. Each convex generator cost is bounded below by its tangent of common positive slope at the submitted generation. At the flat-voltage dispatch both inequalities are tight.",
                solver_metadata=dict(source_variables=v,source_constraints=c,solver_seconds=elapsed,
                    reduced_model=dict(variables=4*len(bus)+2*len(arcs),constraints=8*len(bus)+6*len(arcs),
                        scope="Original nonconvex Gurobi AC model for the periodic dispatch; full-grid optimality proved by a separate unrestricted bound.",
                        native_status=native.get("status"),native_objective=native.get("objective_value"))))
    record["validation"]=mesh_check(data,record)
    if not record["validation"]["passed"]:raise ValueError(record["validation"])
    if time.monotonic()>=deadline:raise TimeoutError("Shared AC solve deadline")
    return record


def run_mesh():
    p=argparse.ArgumentParser();p.add_argument("--connected-ac",action="store_true");p.add_argument("--scale",choices=["large"],default="large")
    p.add_argument("--size",type=int,required=True);p.add_argument("--seed",type=int,required=True);p.add_argument("--time-limit",type=float,default=3600);p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    if not 0<a.time_limit<=3600:raise ValueError("Invalid solve budget")
    deadline=min(time.monotonic()+a.time_limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    recipe=_load_component("solver_code/generator_support/native_recipe.py")
    solver=_load_component("solver_code/solver.py")
    data,flat=mesh_source_inputs(recipe,a.size,a.seed);record=solve_mesh(data,flat,solver,deadline)
    a.out.mkdir(parents=True,exist_ok=True)
    for key,item in (("instance",data),("solution",record)):
        (a.out/(key+".json")).write_text(json.dumps(item,allow_nan=False,separators=(",",":")),encoding="utf-8")

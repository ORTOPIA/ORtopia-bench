"""Solve and verify the one-dimensional package-distance form of the robot/truck model."""
import math
import numpy as np


def construct_robot_market(rng, n):
    if n < 24:
        raise ValueError("The scalable recipe needs at least 24 parcels")
    parcels=[f"p{i}" for i in range(n)]
    zones=["west","east"]
    zone={p:zones[i%2] for i,p in enumerate(parcels)}
    robots={z:[f"r{i}" for i in range(n//4)] for z in zones}
    weights={p:rng.randint(1,4) for p in parcels}
    weights[parcels[-1]]=7
    positions={}
    for z in zones:
        area=[p for p in parcels if zone[p]==z]
        rng.shuffle(area)
        for i,p in enumerate(area):
            positions[p]=0 if i<4 else 28 if i<len(area)//3 else rng.randint(1,27)
    data=dict(P=parcels,Z=zones,R_z=robots,package_zone=zone,weight_kg=weights,
              package_positions=positions,distance_encoding="absolute_position_v1",size_measure=dict.fromkeys(parcels,2),
              m_W=4,m_M=3,c_T=7,c_R=2,fc_T=11,fc_R=2,Q_R=2,Q_T=n//4,D_max=27)
    witness=dict(truck_packages=parcels,robots_used=[],trucks=math.ceil(n/data["Q_T"]))
    return data,witness,dict(witness_feasible=n<=witness["trucks"]*data["Q_T"],
                            perturbation_rejected=n>(witness["trucks"]-1)*data["Q_T"],
                            test="Removing a truck violates its shared load capacity.")


def matching(data, zones):
    """Greedy matching on sorted points: replace the partner of the leftmost point by its closest neighbor."""
    result={}
    for z,group in zones.items():
        eligible=sorted((p for p in group if data["weight_kg"][p]<=data["m_W"] and data["size_measure"][p]<=data["m_M"]),
                        key=data["package_positions"].get)
        pairs=[]
        i=0
        while i+1<len(eligible) and len(pairs)<len(data["R_z"][z]):
            left,right=eligible[i:i+2]
            if data["package_positions"][right]-data["package_positions"][left]<=data["D_max"]:
                pairs.append((left,right))
                i+=2
            else:
                i+=1
        result[z]=pairs
    return result


def check_canonical(data, candidate, tolerance=1e-5):
    try:
        values=candidate.get("variables",candidate.get("decision_values"))
        solution=values.__getitem__
        parcels=data["P"];zones=data["Z"];robots=data["R_z"];location=data["package_positions"]
        expected=1+len(parcels)+(len(parcels)+1)*sum(len(robots[z]) for z in zones)
        if len(values)!=expected:
            raise ValueError("Missing or extra original assignment coordinates")
        def binary(k):
            v=solution(k)
            if type(v) not in (bool,int,float) or not math.isfinite(v) or min(abs(v),abs(1-v))>tolerance:
                raise ValueError("Nonbinary parcel decision "+k)
            return int(v>.5)
        active={(z,r):binary(f"zR[{z},{r}]") for z in zones for r in robots[z]}
        assigned={key:[] for key in active}
        truck=0
        for p in parcels:
            direct=binary(f"xT[{p}]")
            truck+=direct
            count=direct
            for z,r in assigned:
                if binary(f"xR[{p},{z},{r}]"):
                    if data["package_zone"][p]!=z:raise ValueError("Robot assigned outside its zone")
                    assigned[z,r].append(p);count+=1
            if count!=1 or (data["weight_kg"][p]>data["m_W"] or data["size_measure"][p]>data["m_M"]) and not direct:
                raise ValueError("Parcel coverage or truck-only requirement")
        for k,items in assigned.items():
            if len(items)>data["Q_R"]*active[k]:
                raise ValueError("Robot load exceeds mounted capacity")
            if items and max(location[p] for p in items)-min(location[p] for p in items)>data["D_max"]:
                raise ValueError("Robot serves a distance-incompatible pair")
        trucks=solution("yT")
        if type(trucks) not in (int,float) or not math.isfinite(trucks) or abs(trucks-round(trucks))>tolerance or trucks<1-tolerance:
            raise ValueError("Invalid truck count")
        mounted=sum(active.values())
        if truck+mounted>data["Q_T"]*round(trucks):raise ValueError("Shared truck capacity")
        obj=data["c_T"]*truck+data["c_R"]*(len(parcels)-truck)+data["fc_T"]*trucks+(data["fc_R"]+data["c_T"])*mounted
        reported=candidate.get("objective_value")
        if reported is not None and (not math.isfinite(float(reported)) or abs(obj-float(reported))>tolerance):
            raise ValueError("Parcel assignment objective mismatch")
        return dict(passed=True,variables_checked=expected,objective_recomputed=obj,truck_packages=truck,mounted_robots=mounted)
    except (ValueError,TypeError,KeyError,ArithmeticError,AttributeError) as error:
        return dict(passed=False,error=str(error))


def check_submission(data,candidate,ctx):
    from field_alignment import align_variable_values
    parcels=data['P']
    robot_ids=[(z,r) for z in data['Z'] for r in data['R_z'][z]]
    def coordinates():
        for p in parcels:yield f'xT[{p}]'
        for p in parcels:
            for z,r in robot_ids:yield f'xR[{p},{z},{r}]'
        for z,r in robot_ids:yield f'zR[{z},{r}]'
        yield 'yT'
    source=next((s for s in ('decision_values','variables','variable_values') if s in candidate),'decision_values')
    values=candidate.get(source)
    exact=isinstance(values,dict) and len(values)==1+len(parcels)+(len(parcels)+1)*len(robot_ids) and not ctx['name_map'].get('variables') and all(k in values for k in coordinates())
    if not exact:
        names=list(coordinates())
        aligned=align_variable_values(ctx,names,values,source)
        values=aligned if isinstance(aligned,dict) else dict(zip(names,aligned,strict=True))
    if source!='variables' and 'variables' in candidate and candidate['variables']!=values:
        return dict(passed=False,error="Conflicting parcel assignment representations")
    result=check_canonical(data,dict(candidate,variables=values))
    if result['passed'] and ctx['export_values']:ctx['exported_values']=values
    return result


def solve_matrix(data, seconds_left, memory_limit):
    from scipy import sparse
    import gurobipy as gp
    from gurobipy import GRB
    parcels=data["P"];n=len(parcels);zones={z:[p for p in parcels if data["package_zone"][p]==z] for z in data["Z"]}
    pairs=matching(data,zones)
    count=sum(map(len,pairs.values()))
    # This certificate is specific to this generated Q_R=2 cost family.
    if (data["Q_R"],data["c_T"],data["c_R"],data["fc_T"],data["fc_R"])!=(2,7,2,11,2):
        raise ValueError("The unit-pair certificate needs the generated robot cost family")
    ntrucks=math.ceil((n-count)/data["Q_T"])
    lower=7*n-count+11*ntrucks
    truck=np.arange(n,dtype=np.int32)
    parcel_index={p:i for i,p in enumerate(parcels)}
    blocks=[];nz={}
    start=n
    for z,area in zones.items():
        nr=len(data["R_z"][z]);nz[z]=np.arange(start,start+len(area)*nr,dtype=np.int32).reshape(len(area),nr)
        start+=len(area)*nr
    active={}
    for z in zones:
        nr=len(data["R_z"][z]);active[z]=np.arange(start,start+nr,dtype=np.int32);start+=nr
    trucks=start;cols=trucks+1
    def block(rows,columns,coeff,rhs,sense):
        nc=len(rhs)
        mat=sparse.coo_matrix((coeff,(rows,columns)),shape=(nc,cols)).tocsr()
        blocks.append((mat,np.asarray(rhs,dtype=float),np.full(nc,sense,dtype='S1')))
    def one(values,dtype=float):
        return np.ones(len(values),dtype=dtype)
    for z,area in zones.items():
        ix=np.array([parcel_index[p] for p in area],dtype=np.int32);xr=nz[z];nr=xr.shape[1]
        ri=np.r_[np.arange(len(area)),np.repeat(np.arange(len(area)),nr)]
        block(ri,np.r_[truck[ix],xr.ravel()],one(ri),np.ones(len(area)),b'=')
        ri=np.r_[np.tile(np.arange(nr),len(area)),np.arange(nr)]
        block(ri,np.r_[xr.ravel(),active[z]],np.r_[np.ones(xr.size),np.full(nr,-data["Q_R"])],np.zeros(nr),b'<')
        pos=np.array([data["package_positions"][p] for p in area])
        left,right=np.where(np.triu(np.abs(pos[:,None]-pos)>data["D_max"],k=1))
        ids=np.arange(len(left)*nr,dtype=np.int32)
        block(np.tile(ids,2),np.r_[xr[left].ravel(),xr[right].ravel()],np.ones(2*len(ids)),np.ones(len(ids)),b'<')
    direct=np.array([i for i,p in enumerate(parcels) if data["weight_kg"][p]>data["m_W"] or data["size_measure"][p]>data["m_M"]],dtype=int)
    block(np.arange(len(direct)),truck[direct],one(direct),one(direct),b'=')
    loadcols=np.r_[truck,*active.values(),trucks]
    block(np.zeros(len(loadcols),dtype=int),loadcols,np.r_[np.ones(len(loadcols)-1),-data['Q_T']],[0],b'<')
    matrix=sparse.vstack([v[0] for v in blocks],format="csc");rhs=np.concatenate([v[1] for v in blocks]);sense=np.concatenate([v[2] for v in blocks]);del blocks
    objective=np.full(cols,2.0);objective[truck]=7;objective[trucks]=11
    startpoint=np.zeros(cols);startpoint[truck]=1;startpoint[trucks]=ntrucks
    for z,area in zones.items():
        objective[active[z]]=9
        ix={p:i for i,p in enumerate(area)}
        for k,pp in enumerate(pairs[z]):
            startpoint[active[z][k]]=1
            for p in pp:
                startpoint[truck[parcel_index[p]]]=0;startpoint[nz[z][ix[p],k]]=1
    types=np.full(cols,b'B',dtype='S1');types[trucks]=b'I'
    lb=np.zeros(cols);lb[trucks]=1
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1);env.setParam("SoftMemLimit",memory_limit());env.start()
        with gp.loadModel(env=env,numvars=cols,numconstrs=len(rhs),obj=objective,lb=lb,vtype=types,
                          rhs=rhs,sense=sense,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            x=gp.MVar.fromlist(model.getVars());x.Start=startpoint;model.Params.BestObjStop=lower+1e-7
            model.Params.TimeLimit=max(.01,seconds_left()-45);model.optimize()
            if not model.SolCount:raise RuntimeError("Native optimizer did not return the supplied feasible assignment")
            obj=model.ObjVal
            if abs(obj-lower)>1e-6:raise ArithmeticError("Native point did not match the independent lower bound")
            point=np.rint(x.X).astype(np.int32)
            report=dict(status="optimal",objective_value=obj,best_bound=lower,mip_gap=0,
                        native_status=model.Status,runtime_seconds=model.Runtime,
                        solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                                             native_status=model.Status,registered_zero_domain_eliminated=True),
                        certificate=dict(maximum_robot_pairs=count,minimum_trucks=ntrucks,
                           justification="Each disjoint pair saves one unit before truck costs; any robot singleton costs four extra and occupies the same shared truck capacity as direct shipment. Adjacent greedy matching maximizes pairs per zone."))
    variables={f"xT[{p}]":int(point[truck[i]]) for i,p in enumerate(parcels)}
    for z,area in zones.items():
        ix={p:i for i,p in enumerate(area)}
        for j,r in enumerate(data["R_z"][z]):
            variables[f"zR[{z},{r}]"]=int(point[active[z][j]])
            for p in parcels:
                variables[f"xR[{p},{z},{r}]"]=int(point[nz[z][ix[p],j]]) if p in ix else 0
    variables["yT"]=int(point[trucks]);report["variables"]=variables
    report["validation"]=check_canonical(data,report)
    if not report["validation"]["passed"]:raise ValueError(str(report["validation"]))
    return report


import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data):
    if data.get("paired_platoons"):
        from mixed_platoons import solve_junction
        return solve_junction(data)
    ids=unique([v["id"] for v in data["vehicles"]],"vehicles")
    cars={str(v["id"]):v for v in data["vehicles"]}
    par=data["parameters"]
    vl=number(par["speed_limit"],"speed_limit",0,strict=True)
    vt=number(par["passing_speed"],"passing_speed",0)
    accel=number(par["acceleration"],"acceleration",0,strict=True)
    decel=number(par["deceleration"],"deceleration",0,strict=True)
    vchange=number(par["lane_change_speed"],"lane_change_speed",0)
    vavC=number(par["average_CAV_speed"],"average_CAV_speed",0,strict=True)
    vavO=number(par["average_OV_speed"],"average_OV_speed",0,strict=True)
    dr=number(par["vehicle_length"],"vehicle_length",0)+number(par["minimum_gap"],"minimum_gap",0)
    head=number(par["headway_time"],"headway_time",0);dh=number(par["discharge_headway"],"discharge_headway",0)
    ddis=number(par["discharge_distance"],"discharge_distance",0)
    M=number(par["M"],"M",0,strict=True)
    gmin=number(par["min_green"],"min_green",0);gmax=number(par["max_green"],"max_green",gmin)
    phases=list(range(1,9));phase={p:data["phases"][str(p)] for p in phases}
    I={p:number(phase[p]["is_green"],"is_green",0,integer=True) for p in phases}
    if any(v not in (0,1) for v in I.values()):raise ValueError("is_green is binary")
    rings=[list(range(1,5)),list(range(5,9))]
    if any(sum(I[p] for p in ring)!=1 for ring in rings):raise ValueError("Exactly one current green per NEMA ring required")
    elapsed={p:number(phase[p]["elapsed_green"],"elapsed_green",0) for p in phases}
    loss={p:number(phase[p]["lost_time"],"lost_time",0) for p in phases}
    model=gp.Model("P0190_full_high_level_schedule");model.Params.OutputFlag=0
    theta=model.addVars(phases,lb=gmin,ub=gmax,name="theta")
    green=model.addVars(phases,lb=0,name="remaining_green");red=model.addVars(phases,lb=0,name="remaining_red")
    cycle=model.addVar(lb=0,name="cycle")
    for ring in rings:
        current=next(p for p in ring if I[p]);ordered=ring[ring.index(current):]+ring[:ring.index(current)]
        model.addConstr(gp.quicksum(theta[p] for p in ring)==cycle)
        for p in ordered:
            model.addConstr(green[p]==I[p]*(theta[p]-elapsed[p]-loss[p]))
            before=ordered[1:ordered.index(p)]
            model.addConstr(red[p]==(1-I[p])*(green[current]+loss[current]+gp.quicksum(theta[q] for q in before)))
    model.addConstr(theta[1]+theta[2]==theta[5]+theta[6]);model.addConstr(theta[3]+theta[4]==theta[7]+theta[8])
    action=model.addVars(ids,[0,1,2],vtype=GRB.BINARY,name="delta")
    alpha=model.addVars(ids,vtype=GRB.BINARY,name="alpha");beta=model.addVars(ids,vtype=GRB.BINARY,name="beta")
    arrival=model.addVars(ids,lb=0,name="arrival");delay=model.addVars(ids,lb=0,name="delay")
    discharge=model.addVars(ids,lb=0,name="discharge")
    counts=model.addVars(ids,["r","c","l"],lb=0,vtype=GRB.INTEGER,name="queue")
    products={}
    # Products are cached for each front vehicle and movement.
    def queue_term(front,movement,isgreen):
        key=front,movement,isgreen
        if key not in products:
            z=model.addVar(vtype=GRB.BINARY,name=f"queue_product[{front},{movement},{isgreen}]")
            u=1-alpha[front] if isgreen else beta[front]
            model.addConstr(z<=u);model.addConstr(z<=action[front,movement]);model.addConstr(z>=u+action[front,movement]-1)
            products[key]=z
        return products[key]
    def front(c,lane):
        return [k for k in ids if str(cars[k]["approach"])==str(c["approach"]) and int(cars[k]["lane"])==lane and float(cars[k]["position"])>float(c["position"])]
    facts={}
    for k in ids:
        c=cars[k];ap=str(c["approach"]);j=number(c["lane"],"lane",1,integer=True)
        road=data["approaches"][ap];lanes=number(road["lanes"],"lanes",1,integer=True)
        if j>lanes or c["kind"] not in ("CAV","OV"):raise ValueError("Invalid lane or vehicle kind")
        position=number(c["position"],"position");speed=number(c["speed"],"speed",0)
        distance=number(c["distance_to_stop"],"distance_to_stop",0)
        lat=number(c["lateral_speed"],"lateral_speed");offset=number(c["lateral_offset"],"lateral_offset")
        da=number(c["acceleration_distance"],"acceleration_distance",0);dd=number(c["deceleration_distance"],"deceleration_distance",0)
        nochange=any(number(a,"CNL lower")<=position<=number(b,"CNL upper") for a,b in road["no_change_intervals"])
        targets=[number(v,"target_lane",1,integer=True) for v in c["target_lanes"]]
        allowed=[number(v,"allowed_lane",1,integer=True) for v in c["allowed_lanes"]]
        if not targets or any(v>lanes for v in targets+allowed):raise ValueError("Invalid target/allowed lanes")
        model.addConstr(action.sum(k,"*")==1);model.addConstr(delay[k]==arrival[k]-distance/vl)
        if nochange:model.addConstr(action[k,1]==1)
        if c["kind"]=="OV":
            fixed=0 if lat>0 and offset>=0.2 else 2 if lat<0 and offset<=-0.2 else 1
            model.addConstr(action[k,fixed]==1)
        physical=(distance-da-dd)/vl+(vl-speed)/accel+(vl-vt)/decel if distance>=da+dd else distance/(vavC if c["kind"]=="CAV" else max(speed,vavO))
        model.addConstr(arrival[k]>=physical)
        if distance<=ddis and number(c["red_on_entry"],"red_on_entry",0,integer=True)==1:model.addConstr(alpha[k]==1)
        for movement in (0,1,2):
            lane=j+1-movement
            if lane<1 or lane>lanes:
                model.addConstr(action[k,movement]==0);continue
            if c["kind"]=="CAV" and lane not in allowed:model.addConstr(action[k,movement]==0)
            p=int(road["phase_for_lane"][str(lane)])
            if p not in phases:raise ValueError("Invalid phase mapping")
            if c["kind"]=="CAV" and movement!=1:
                others=[cars[h] for h in ids if h!=k and str(cars[h]["approach"])==ap and int(cars[h]["lane"])==lane]
                before=[v for v in others if float(v["position"])>position]
                behind=[v for v in others if float(v["position"])<=position]
                margins=[speed-vchange]
                if before:
                    neighbour=min(before,key=lambda v:float(v["position"]))
                    margins.append(float(neighbour["position"])-position-max((speed**2-float(neighbour["speed"])**2)/(2*decel)+dr,dr+head*speed))
                if behind:
                    neighbour=max(behind,key=lambda v:float(v["position"]))
                    margins.append(position-float(neighbour["position"])-max((float(neighbour["speed"])**2-speed**2)/(2*decel)+dr,dr+head*speed))
                for margin in margins:model.addConstr(margin>=-M*(1-action[k,movement]))
                ncg=number(c["nonconflicting_gap"][str(movement)],"nonconflicting_gap",0,integer=True)
                if ncg not in (0,1):raise ValueError("nonconflicting_gap must be binary")
                target_move=(movement==0 and j<min(targets)) or (movement==2 and j>max(targets))
                if target_move and min(margins)>=0 and ncg and not nochange:model.addConstr(action[k,movement]==1)
            selected=action[k,movement]
            def conditional(con):model.addGenConstrIndicator(selected,True,con)
            # Equations (27)-(31) retain the original two-sided inequalities.
            expr=I[p]*(arrival[k]-green[p])
            conditional(expr<=M*(1-alpha[k]));conditional(expr>=-M*alpha[k])
            expr=I[p]*(green[p]+loss[p]+cycle-theta[p]+discharge[k]-arrival[k])
            conditional(expr<=M*alpha[k]);conditional(expr>=-M*(1-alpha[k]))
            expr=(1-I[p])*(red[p]+theta[p]-arrival[k])
            conditional(expr<=M*beta[k]);conditional(expr>=-M*(1-beta[k]))
            conditional(beta[k]>=1-I[p]);conditional(beta[k]<=1+I[p])
            conditional(arrival[k]>=(1-I[p])*(red[p]+discharge[k]))
            for label,lane0,move0 in (("r",lane-1,0),("c",lane,1),("l",lane+1,2)):
                ahead=front(c,lane0)
                conditional(counts[k,label]==gp.quicksum(queue_term(h,move0,bool(I[p])) for h in ahead))
                for h in ahead:
                    both=model.addVar(vtype=GRB.BINARY,name=f"headway_active[{k},{movement},{h}]")
                    model.addConstr(both<=selected);model.addConstr(both<=action[h,move0]);model.addConstr(both>=selected+action[h,move0]-1)
                    model.addGenConstrIndicator(both,True,arrival[k]>=arrival[h]+dh)
        model.addConstr(discharge[k]==dh*counts.sum(k,"*"))
        facts[k]={"original_lane":j,"physical_earliest":physical}
    for group in data["gap_conflicts"]:
        terms=[]
        for k,movement in group:
            if str(k) not in cars or movement not in (0,2):raise ValueError("Invalid gap-conflict member")
            terms.append(action[str(k),movement])
        model.addConstr(gp.quicksum(terms)<=1)
    model.setObjective(delay.sum()+action.sum("*",0)+action.sum("*",2),GRB.MINIMIZE)
    checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),"objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        result["validation"]=model._full_constraint_validation
        result["variables"]={v.VarName:v.X for v in model.getVars()}
        result["signals"]={str(p):{"duration":theta[p].X,"remaining_green":green[p].X,"remaining_red":red[p].X} for p in phases}
        result["vehicles"]={k:{"lane":facts[k]["original_lane"]+1-max((0,1,2),key=lambda a:action[k,a].X),"arrival":arrival[k].X,"delay":delay[k].X,"queue":sum(counts[k,s].X for s in ("r","c","l"))} for k in ids}
        obj=sum(arrival[k].X-float(cars[k]["distance_to_stop"])/vl+action[k,0].X+action[k,2].X for k in ids)
        result["verification"]={"independent_objective":obj,"passed":abs(obj-model.ObjVal)<1e-4}
    if model.SolCount and not result["verification"]["passed"]:raise ValueError("Independent objective check failed")
    return result

if __name__=="__main__":cli(solve)

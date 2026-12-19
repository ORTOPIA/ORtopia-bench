
from solver_support import cli, number, unique
from model_impl import solve as run_model
from complete_jobshop_check import check_schedule

def solve(data):
    if data.get('synchronized_wave_schedule'):
        from shop_waves import solve_job_waves
        return solve_job_waves(data)
    ops=data["operations"]
    ids=unique([op["operation_id"] for op in ops],"operation_id")
    mapping={str(op["operation_id"]):op for op in ops}
    for i,op in mapping.items():
        unique([g.get("necessary_resource_id",j+1) for j,g in enumerate(op["necessary_resources"])],"group ids")
        for g in op["necessary_resources"]:
            for r in unique(g["available_resources"],"available_resources"):
                number(op["processing_time_by_resource"][r],"processing_time",0)
        if any(str(p) not in mapping for p in op.get("predecessors",[])):
            raise ValueError("Unknown predecessor")
    visiting,done=set(),set()
    def visit(i):
        if i in visiting: raise ValueError("Precedence graph must be acyclic")
        if i in done:return
        visiting.add(i)
        for p in mapping[i].get("predecessors",[]):visit(str(p))
        visiting.remove(i);done.add(i)
    for i in ids:visit(i)
    result=run_model(data)
    if result.get("objective_value") is not None:
        schedule={o["operation_id"]:o for o in result["operations"]}
        violation=0.0
        for i,o in schedule.items():
            op=mapping[i]
            used=[a["resource_id"] for a in o["assigned_resources"]]
            if len(used)!=len(set(used)):raise ValueError("Resource reused in simultaneous groups")
            violation=max(violation,-o["start_time"])
            for r in used: violation=max(violation,op["processing_time_by_resource"][r]-o["duration"])
            for p in op.get("predecessors",[]):violation=max(violation,schedule[str(p)]["end_time"]-o["start_time"])
            for j,other in schedule.items():
                if i>=j:continue
                shared=set(used)&{a["resource_id"] for a in other["assigned_resources"]}
                if shared:
                    overlap=min(o["end_time"],other["end_time"])-max(o["start_time"],other["start_time"])
                    violation=max(violation,overlap)
        objective=max(o["end_time"] for o in schedule.values())
        error=abs(objective-result["objective_value"])
        result["verification"]={"independent_objective":objective,"objective_error":error,
            "max_schedule_violation":violation,"passed":max(error,violation)<=1e-4}
        complete=result['full_constraint_validation'];schedule_check=check_schedule(data,result)
        result['verification']={'passed':complete['passed'] and schedule_check['passed'],'coded_model':complete,'all_tex_constraints':schedule_check}
        if not result['verification']['passed']:raise ValueError('Full job-shop constraint validation failed')
    return result

if __name__ == "__main__":
    cli(solve)

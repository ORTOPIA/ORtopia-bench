"""Independent check of every selected set-partitioning equation and domain."""
import math

def check_partition(incidence, costs, values, objective_value, tolerance=1e-5):
    errors=[];maximum=0.;checks=0
    if len(values)!=len(costs) or any(len(row)!=len(costs) for row in incidence):
        return {"passed":False,"errors":["missing/mismatched decision dimension"]}
    def test(name, violation):
        nonlocal maximum,checks
        checks+=1
        if not math.isfinite(violation): errors.append({"constraint":name,"violation":"nonfinite"});return
        maximum=max(maximum,violation)
        if violation>tolerance:errors.append({"constraint":name,"violation":violation})
    for j,x in enumerate(values):
        if not isinstance(x,(int,float)) or not math.isfinite(x):test("binary[%s]"%j,float("inf"));continue
        test("binary[%s]"%j,max(0.,-x,x-1,abs(x-round(x))))
    if not errors:
        for i,row in enumerate(incidence):test("exact_partition[%s]"%i,abs(math.fsum(a*x for a,x in zip(row,values))-1))
        objective=math.fsum(c*x for c,x in zip(costs,values));test("objective",abs(objective-objective_value))
    else:objective=None
    return {"passed":not errors,"complete_for_selected_tex":True,"checked":checks,"max_violation":maximum,"errors":errors,"objective_recomputed":objective,"tolerance":tolerance,"groups":["exact_partition","binary_domain","objective"]}

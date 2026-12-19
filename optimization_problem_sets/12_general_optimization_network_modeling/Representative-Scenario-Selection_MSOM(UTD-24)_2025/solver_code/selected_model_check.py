"""Direct original nonlinear scenario-fitting constraints, without trusting lifts."""
import math

def check_fitting(M,D,J,q,obs,values,objective_value,tolerance=1e-5):
    errors=[];maximum=0.;checks=0
    def test(group,violation):
        nonlocal maximum,checks
        checks+=1
        if not math.isfinite(violation):errors.append({"group":group,"violation":"nonfinite"});return
        maximum=max(maximum,violation)
        if violation>tolerance:errors.append({"group":group,"violation":violation})
    def val(name):
        v=float(values[name])
        if not math.isfinite(v):raise ValueError('nonfinite '+name)
        return v
    try:
        representatives={d:[val('representative[%d,%d]'%(a,k+1)) for k in range(q)] for a,d in enumerate(D)}
        terms=[]
        for d,vector in representatives.items():
            for v in vector:test('representative_nonnegative',max(0.,-v))
        for b,m in enumerate(M):
            weights={}
            for c,i in enumerate(J[m]):
                total=[]
                for a,d in enumerate(D):
                    weight=val('assignment[%d,%d,%d]'%(a,c,b));weights[d,i]=weight;total.append(weight)
                    test('assignment_nonnegative',max(0.,-weight))
                    distance=math.fsum((representatives[d][k]-obs[i][k])**2 for k in range(q));terms.append(weight*distance)
                test('assignment_normalization',abs(math.fsum(total)-1))
            for a,d in enumerate(D):
                prob=val('probability[%d,%d]'%(a,b));test('probability_nonnegative',max(0.,-prob))
                test('probability_definition',abs(prob-math.fsum(weights[d,i] for i in J[m])/len(J[m])))
        original=math.fsum(terms);t=val('t');test('original_cubic_value_equality',abs(t-original));test('objective',abs(t-objective_value))
    except (ValueError,KeyError,TypeError,OverflowError) as exc:return {"passed":False,"errors":[str(exc)]}
    return {"passed":not errors,"complete_for_selected_tex":True,"checked":checks,"max_violation":maximum,"errors":errors[:100],"original_objective_recomputed":original,"tolerance":tolerance}

"""Current entry: every Gurobi model receives3600seconds; mathematical core preserved."""
import argparse, importlib.util, json, sys, tempfile
from pathlib import Path
import gurobipy as gp

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

_core_path=Path(__file__).with_name("solver_core.py")
_spec=importlib.util.spec_from_file_location("retained_core_168",_core_path)
core=importlib.util.module_from_spec(_spec);sys.modules[_spec.name]=core;_spec.loader.exec_module(core)
_Base=gp.Model
class CurrentBudgetModel(_Base):
    def optimize(self,*args,**kwargs):
        self.Params.TimeLimit=3600
        self.Params.Threads=2
        self.Params.FeasibilityTol=1e-8
        self.Params.IntFeasTol=1e-9
        self.Params.NumericFocus=2
        answer=super().optimize(*args,**kwargs)
        self._full_constraint_validation=_validation.audit_gurobi_model(self) if self.SolCount else None
        return answer
gp.Model=CurrentBudgetModel
for _name in ("validate_instance","build_model","validate","build","status_name"):
    if hasattr(core,_name):globals()[_name]=getattr(core,_name)
def solve(data):
    if data.get('affine_policy_assembly')=='simplex_demand_v2':
        from affine_policy import simplex_solve
        return simplex_solve(data)
    if data.get('affine_policy_assembly')=='two_endpoint_v1':
        from affine_policy import solve_policy
        return solve_policy(data,core,3600)
    pid=168
    if pid==168:
        m=gp.Model("current_affine_robust_UC");core.build_model(gp,gp.GRB,m,core.validate_instance(data,lambda:None),lambda:None);m.optimize()
    elif pid==201:
        m,_=core.build(data,core.validate(data));m.optimize()
    elif pid==427:
        with tempfile.TemporaryDirectory(prefix="ocp_current_") as td:
            inp=Path(td)/"input.json";out=Path(td)/"result.json";inp.write_text(json.dumps(data),encoding="utf-8")
            sys.argv=[str(_core_path),"--instance",str(inp),"--output",str(out),"--time-limit","3660"]
            core.main();return json.loads(out.read_text(encoding="utf-8"))
    else:
        return core.solve(data)
    return {"status":"validation_failed" if m.SolCount and not m._full_constraint_validation["passed"] else int(m.Status),"validation":m._full_constraint_validation,"decision_values":{v.VarName:v.X for v in m.getVars()} if m.SolCount else {},"objective_value":m.ObjVal if m.SolCount else None,"variables":{v.VarName:v.X for v in m.getVars()} if m.SolCount else {},"time_limit_seconds":3600,"runtime_seconds":m.Runtime}
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--instance",required=True);p.add_argument("--output",required=True);p.add_argument("--time-limit",type=float,default=3600);args=p.parse_args()
    if args.time_limit!=3600:p.error("This current collection uses3600seconds per model.")
    result=solve(json.loads(Path(args.instance).read_text(encoding="utf-8-sig")))
    Path(args.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False),encoding="utf-8")

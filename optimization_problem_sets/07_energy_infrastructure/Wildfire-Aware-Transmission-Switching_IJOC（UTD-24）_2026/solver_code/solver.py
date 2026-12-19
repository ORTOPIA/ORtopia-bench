"""Current entry: every Gurobi model receives3600seconds; mathematical core preserved."""
import argparse, importlib.util, json, sys, tempfile
from pathlib import Path
import gurobipy as gp
from constraint_validation import checked_optimize
_core_path=Path(__file__).with_name("solver_core.py")
_spec=importlib.util.spec_from_file_location("retained_core_201",_core_path)
core=importlib.util.module_from_spec(_spec);sys.modules[_spec.name]=core;_spec.loader.exec_module(core)
_Base=gp.Model
class CurrentBudgetModel(_Base):
    def optimize(self,*args,**kwargs):
        self.Params.TimeLimit=3600
        self.Params.Threads=2
        self.Params.FeasibilityTol=1e-8
        self.Params.IntFeasTol=1e-9
        self.Params.NumericFocus=2
        return super().optimize(*args,**kwargs)
gp.Model=CurrentBudgetModel
for _name in ("validate_instance","build_model","validate","build","status_name"):
    if hasattr(core,_name):globals()[_name]=getattr(core,_name)
def solve(data):
    if data.get('unit_metering',{}).get('encoding')=='ordered_dispatch_thresholds_v1':
        from distributed_generation import solve_devices
        return solve_devices(data,core)
    pid=201
    if pid==168:
        m=gp.Model("current_affine_robust_UC");core.build_model(gp,gp.GRB,m,core.validate_instance(data,lambda:None),lambda:None);checked_optimize(m)
    elif pid==201:
        m,_=core.build(data,core.validate(data));checked_optimize(m)
    elif pid==427:
        with tempfile.TemporaryDirectory(prefix="ocp_current_") as td:
            inp=Path(td)/"input.json";out=Path(td)/"result.json";inp.write_text(json.dumps(data),encoding="utf-8")
            sys.argv=[str(_core_path),"--instance",str(inp),"--output",str(out),"--time-limit","3660"]
            core.main();return json.loads(out.read_text(encoding="utf-8"))
    else:
        return core.solve(data)
    return {"status":int(m.Status),"objective_value":m.ObjVal if m.SolCount else None,"variables":{v.VarName:v.X for v in m.getVars()} if m.SolCount else {},"time_limit_seconds":3600,"runtime_seconds":m.Runtime,"validation":getattr(m,"_full_constraint_validation",None)}
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--instance",required=True);p.add_argument("--output",required=True);p.add_argument("--time-limit",type=float,default=3600);args=p.parse_args()
    if args.time_limit!=3600:p.error("This current collection uses3600seconds per model.")
    result=solve(json.loads(Path(args.instance).read_text(encoding="utf-8-sig")))
    Path(args.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False),encoding="utf-8")

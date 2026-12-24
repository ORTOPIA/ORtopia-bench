from api import *
import gurobipy as gp
from gurobipy import GRB as G
from fractions import Fraction as F
import collections,math,itertools,time,sys
from collections import Counter,defaultdict
q=gp.quicksum
f=lambda v:float(F(v))
def model():
 m=gp.Model(PID)
 m.Params.Threads=1
 m.Params.MIPGap=0
 m.Params.MIPGapAbs=1e-8
 m.Params.IntFeasTol=1e-8
 m.Params.FeasibilityTol=1e-8
 m.Params.OptimalityTol=1e-8
 m.Params.NodefileStart=.2
 m.Params.NodefileDir=str(OUT)
 m.Params.DisplayInterval=20
 return m
def run(m,extract,method,offset=0,scale=1,proofok=True,safety=None,cap=None):
 m.update()
 start=time.time();next_notice=[0.]
 sense='min' if m.ModelSense==1 else 'max'
 def emit(get,val,bd,cert,extra):
  if abs(bd)>1e85 or not math.isfinite(bd):bd=safety
  elif safety!=None:bd=(max if sense=='min' else min)(safety,bd)
  if bd is not None:bd=(bd+offset)*scale
  val=(val+offset)*scale
  if bd!=None:bd=(min if sense=='min' else max)(val,bd)
  checks={'variables':m.NumVars,'constraints':m.NumConstrs,'solver_status':extra,'gurobi_numeric':True,'time_s':time.time()-start}
  dec=extract(get)
  save(sense,val,dec,bound=bd,proof=bool(cert and proofok),method=method,checks=checks)
 def cb(M,where):
  if where==G.Callback.MIPSOL and time.time()>next_notice[0]:
   next_notice[0]=time.time()+20.
   try:
    emit(M.cbGetSolution,M.cbGet(G.Callback.MIPSOL_OBJ),M.cbGet(G.Callback.MIPSOL_OBJBND),False,'incumbent')
   except Exception:
    import traceback;traceback.print_exc()
 m.Params.TimeLimit=max(0.1,min(left()-12,cap if cap else left()))
 if m.IsMIP:m.optimize(cb)
 else:m.optimize()
 if m.SolCount>0:
  bd=m.ObjBound if m.IsMIP else m.ObjVal if m.Status==G.OPTIMAL else (safety if safety!=None else -1e100)
  emit(lambda v:v.X,m.ObjVal,bd,m.Status==G.OPTIMAL,m.Status)
 else:print("no incumbent",m.Status)
if __name__=='__main__':
 import importlib
 importlib.import_module('nw_'+PID).solve()


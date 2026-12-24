def gurobi(tag):
    import gurobipy as gp
    e=gp.Env(empty=True);e.setParam('OutputFlag',0);e.start()
    m=gp.Model(tag,env=e)
    m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.FeasibilityTol=1e-8;m.Params.OptimalityTol=1e-8
    return m


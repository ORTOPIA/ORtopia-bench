"""Time-coupled commitment with strictly increasing downtime-dependent start costs."""
import gurobipy as gp
import numpy as np




def structure(d,a):
    return dict(positive_increasing_temporal_start_costs=bool(np.all(a['start_cost']>0) and np.all(np.diff(a['start_cost'],axis=1)>0)),
                multislot_minimum_up_down=bool(np.min(a['up'])>=2 and np.min(a['down'])>=2),
                ramp_constraints_limit_output_change=bool(np.all(a['ramp_up']<a['capacity']-a['minimum']) and np.all(a['ramp_down']<a['capacity']-a['minimum'])),
                heterogeneous_units=bool(len(np.unique(a['fuel']))==len(a['capacity'])),
                variable_reserve=bool(np.min(a['reserve'])>0 and np.ptp(a['demand'])>0))


def build(env,d,a):
    n=len(a['capacity']);T=len(a['demand']);m=gp.Model(env=env);m.Params.Method=1
    X,Y,Z=[m.addMVar((n,T),vtype='B') for _ in range(3)]
    Q,P,R=[m.addMVar((n,T)) for _ in range(3)]
    m.addConstr(Y[:,0]-Z[:,0]==X[:,0]-a['initial'])
    m.addConstr(Y[:,1:]-Z[:,1:]==X[:,1:]-X[:,:-1])
    for delta,starts,rhs in [(a['up'],Y,X),(a['down'],Z,1-X)]:
        for width in np.unique(delta):
            idx=np.flatnonzero(delta==width)
            windows=sum(starts[idx,j:T-width+1+j] for j in range(width))
            m.addConstr(windows<=rhs[idx,width-1:])
    m.addConstr(P[:,0]-a['initial_power']<=a['ramp_up']*a['initial']+a['start_ramp']*Y[:,0])
    m.addConstr(a['initial_power']-P[:,0]<=a['ramp_down']*X[:,0]+a['stop_ramp']*Z[:,0])
    m.addConstr(P[:,1:]-P[:,:-1]<=a['ramp_up'][:,None]*X[:,:-1]+a['start_ramp'][:,None]*Y[:,1:])
    m.addConstr(P[:,:-1]-P[:,1:]<=a['ramp_down'][:,None]*X[:,1:]+a['stop_ramp'][:,None]*Z[:,1:])
    m.addConstr(P>=a['minimum'][:,None]*X);m.addConstr(P<=R);m.addConstr(R<=a['capacity'][:,None]*X)
    m.addConstr(P.sum(axis=0)>=a['demand']);m.addConstr(R.sum(axis=0)>=a['demand']+a['reserve'])
    history=X[:,:-1]
    for lag in range(1,T):
        m.addConstr(Q[:,lag:]>=a['start_cost'][:,lag-1,None]*(X[:,lag:]-history))
        if lag<T-1:history=history[:,1:]+X[:,:-(lag+1)]
    m.setObjective((a['fixed'][:,None]*X+a['fuel'][:,None]*P+Q).sum())
    def read(x):
        all_=x.reshape(6,n,T)
        return dict(on=all_[0]>.5,start=all_[1]>.5,stop=all_[2]>.5,start_charge=all_[3],power=all_[4],headroom=all_[5])
    return m,None,read


def verify(d,a,s):
    x=s['on'].astype(float);y=s['start'].astype(float);z=s['stop'].astype(float)
    q=s['start_charge'];p=s['power'];r=s['headroom'];T=x.shape[1]
    prev=np.c_[a['initial'],x[:,:-1]];prevp=np.c_[a['initial_power'],p[:,:-1]]
    residual=[np.max(np.abs(y-z-x+prev)),np.max(-q),np.max(a['minimum'][:,None]*x-p),np.max(p-r),np.max(r-a['capacity'][:,None]*x),
              np.max(a['demand']-p.sum(axis=0)),np.max(a['demand']+a['reserve']-r.sum(axis=0)),
              np.max(p-prevp-a['ramp_up'][:,None]*prev-a['start_ramp'][:,None]*y),
              np.max(prevp-p-a['ramp_down'][:,None]*x-a['stop_ramp'][:,None]*z)]
    for delta,flags,rhs in [(a['up'],y,x),(a['down'],z,1-x)]:
        for length in np.unique(delta):
            ids=delta==length
            actual=np.lib.stride_tricks.sliding_window_view(flags[ids],length,axis=1).sum(axis=2)
            residual.append(np.max(actual-rhs[ids,length-1:]))
    prefix=np.c_[np.zeros(len(x)),x.cumsum(axis=1)]
    for lag in range(1,T):
        summed=prefix[:,lag:T]-prefix[:,:T-lag]
        residual.append(np.max(a['start_cost'][:,lag-1,None]*(x[:,lag:]-summed)-q[:,lag:]))
    value=np.sum(a['fixed'][:,None]*x+a['fuel'][:,None]*p+q)
    return dict(passed=bool(max(residual)<2e-5),objective=float(value),largest_residual=float(max(residual)))

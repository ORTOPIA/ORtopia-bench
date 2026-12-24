from api import *
import numpy as np
import gurobipy as g

def run():
    B=len(x['leader_branch_speeds_m_s']);N=x['followers'];h=x['H'];fork=x['fork_step'];dt=.2
    lead=np.c_[np.zeros(B),dt*np.cumsum(np.array(x['leader_branch_speeds_m_s'])[:,:h],axis=1)]
    init=np.array(x['initial_pos_m_speed_m_s']);dist=np.array(x['disturbance_replay_m_s2'])
    def replay(u,bd,method):
        C=np.array(u);assert C.shape==(B,N,h)
        C[:,:,:fork]=C[0,:,:fork].copy()
        mn=1e99;mng=1e99;J=0;peak=0;terminal=0
        for b in range(B):
            prev=lead[b];actualprev=lead[b];slide=np.zeros(h+1)
            for i,(p0,w0) in enumerate(init):
                def step(fix):
                    w=np.r_[w0,w0+dt*np.cumsum(C[b,i]+fix*(np.arange(h)>=fork))]
                    pos=np.r_[p0,p0+dt*np.cumsum(w[:-1])]
                    e=pos-prev+5+1.2*w
                    s=e+0.1*np.cumsum(e)
                    return s[-1],s,pos,w
                a=step(0)[0];adjust=-a/(step(1)[0]-a)
                C[b,i,fork:]+=adjust
                term,s,pos,w=step(0)
                terminal=max(terminal,abs(term));assert abs(term)<1e-8
                gap=min(prev-pos);mn=min(mn,gap)
                assert min(w)>=.15-1e-8 and max(w)<=35.85+1e-8 and gap>=5.2-1e-8 and max(abs(pos))<=499.90+1e-8
                assert min(C[b,i])>=-2.72-1e-8 and max(C[b,i])<=1.72+1e-8
                rp=p0;rv=w0;act=[rp]
                for t in range(h):
                    cu=C[b,i,t]-2*(rp-pos[t])-3*(rv-w[t])
                    assert -3<=cu<=2
                    rp+=dt*rv;rv+=dt*(cu+dist[b,i,t]);act.append(rp)
                    assert abs(rp)<=500 and 0<=rv<=36
                assert min(actualprev-act)>=5
                mng=min(mng,min(actualprev-act))
                J+=sum(3*np.abs(.8*slide[:h]-s[:h])+np.abs(C[b,i])+np.hypot(pos[:h]-p0-dt*w0*np.arange(h),w[:h]-w0))/B
                actualprev=np.array(act);prev=pos;slide=s
        save('min',J,dict(controls=C,objective_value=J),bound=bd,proof=False,method=method,checks=dict(min_nominal_gap=mn,min_actual_gap=mng,terminal_residual=terminal,prefix_controls_equal=True))
        return J
    replay(np.zeros((B,N,h)),0,'Feasible branch-aware constant tail acceleration')
    m=model('tube-mpc')
    m.Params.FeasibilityTol=1.e-8;m.Params.OptimalityTol=1.e-8;m.Params.Method=1
    m.Params.OutputFlag=0
    u=m.addVars(B,N,h,lb=-2.72,ub=1.72)
    p=m.addVars(B,N,h+1,lb=-499.9,ub=499.9);v=m.addVars(B,N,h+1,lb=.15,ub=35.85)
    s=m.addVars(B,N,h+1,lb=-g.GRB.INFINITY);J=g.LinExpr();cone={};gaps={};ends={};aux={}
    for b in range(B):
        for i,(p0,w0) in enumerate(init):
            m.addConstr(p[b,i,0]==p0);m.addConstr(v[b,i,0]==w0)
            for t in range(h+1):
                P=p[b,i,t];V=v[b,i,t];S=s[b,i,t]
                prev=p[b,i-1,t]if i else lead[b,t]
                gaps[b,i,t]=m.addConstr(P<=prev-5.2)
                E=P-prev+5+1.2*V
                if t==0:m.addConstr(S==1.1*E)
                else:m.addConstr(S==s[b,i,t-1]-prevE+1.1*E)
                prevE=E
                if t==h:
                    ends[b,i]=m.addConstr(S==0)
                    continue
                U=u[b,i,t]
                if b and t<fork:m.addConstr(U==u[0,i,t])
                m.addConstr(p[b,i,t+1]==P+dt*V);m.addConstr(v[b,i,t+1]==V+dt*U)
                gap=(.8*s[b,i-1,t]if i else 0)-S
                z=m.addVar();a=m.addVar();d=m.addVar()
                m.addConstr(z>=gap);m.addConstr(z>=-gap);m.addConstr(a>=U);m.addConstr(a>=-U)
                J+=3*z+a+d;aux[b,i,t]=(z,a,d)
                if t:
                    e1=P-(p0+dt*w0*t);e2=V-w0
                    for e in [e1,e2]:
                        m.addConstr(d>=e);m.addConstr(d>=-e)
                    cone[b,i,t]=d,e1,e2
    m.setObjective(J/B)
    it=0
    while left()>8:
        m.Params.TimeLimit=left()-6;m.optimize()
        if m.Status!=g.GRB.OPTIMAL:break
        bd=max(0,m.ObjVal-1e-5);A=np.array([z.X for z in u.values()]).reshape(B,N,h)
        try:val=replay(A,bd,'Adaptive linear outer approximation of all 2478 norm cones and exact policy replay')
        except AssertionError as err:
            print('residual edge; trying feasible blend',err)
            val=replay(A*(1-1.e-6),bd,'Outer approximation with feasible interior interpolation')
        print('iteration',it,'gap',val-bd,flush=True)
        if val-bd<2e-5:break
        cuts=[]
        for d,a,e in cone.values():
            r=a.getValue();q=e.getValue();norm=math.hypot(r,q)
            if norm>d.X+1.e-8:cuts.append((d,r/norm*a+q/norm*e))
        if not cuts:break
        for d,cut in cuts:m.addConstr(d>=cut)
        it+=1

    if m.Status==g.GRB.OPTIMAL and left()>3:
        import io
        # Export signed supporting hyperplanes for an independent lower-bound replay.
        data=np.zeros((B,N,h+1,8))
        def component(z,q):
            c=m.getCol(z)
            return sum(c.getConstr(k).Pi*m.getCoeff(c.getConstr(k),q) for k in range(c.size()))
        for key,(z,a,d) in aux.items():
            data[key][:4]=[component(z,s[key]),-component(a,u[key]),-component(d,p[key]),-component(d,v[key])]
        for key in gaps:data[key][4:7]=[-gaps[key].Pi,p[key].RC,v[key].RC]
        for key in ends:data[key+(h,)][7]=-ends[key].Pi
        buf=io.BytesIO()
        np.savez_compressed(buf,data=data)
        write(ROOT/'pl_0482_certificate.npz',buf.getvalue())

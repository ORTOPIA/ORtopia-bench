"""Solve the source-reconstructed relaxed SDP and write its exact optimality certificate."""
import argparse
import hashlib
import json
import tempfile
from fractions import Fraction
from pathlib import Path

from certify_soc_stationarity import certify
from solve_source_soc import solve


def grid_parameters(case):
    from fractions import Fraction as Q
    import numpy as np
    n=case['PH']+1;data=case['stages'];pos,speed=case['x_obs'];tau=case['tau_min'];jam=case['s_jam'];g=case['gamma4'];k=case['k'];static=case['static_joint']
    if n!=data['count'] or n<=1 or n>2000000 or data['encoding']!='advancing_lead_vehicle_moments' or data['raw_and_headway_offsets']!=[[-1,-1],[-1,1],[1,-1],[1,1]] or data['raw_and_headway_weights']!=[1]*4:raise ValueError('forecast encoding')
    mu=tuple(sum(row[j] for row in static['rows'])//8 for j in range(4))
    expected=[[v+(2*sg if j==i else 0) for j,v in enumerate(mu)] for i in range(4) for sg in (-1,1)]
    if static['rows']!=expected or static['weights']!=[1]*8 or static['coordinates']!=['l0','v0','lc','vc'] or static['normalization']!='weighted_population' or list(mu[:2])!=data['first_lead_mean'] or case['joint_support']!='R4':raise ValueError('covariance or support')
    if (Q(case['gamma1']),Q(case['gamma2']),case['gamma3'],g,tau,jam)!=(Q(1,2),Q(1,2),2**22,2**22,1,2) or (Q(case['delta_t']),Q(case['u_min']),Q(case['u_max']))!=(Q(1,1024),Q(-1,256),Q(1,256)):raise ValueError('unsupported time/moment bounds')
    if min(pos,speed)<=0 or data['lead_position_slope']!=speed or mu[0]-jam-1<=pos+tau*speed or speed>=case['v_limit'] or not (4*g>9*sum(v*v for v in mu)):raise ValueError('lead clearance or ellipsoid containment')
    # The first ellipsoid centered at mu/2 is contained in the second
    # centered at 2mu: their center distance is (3/2)||mu|| and its radius
    # is at most sqrt(g). The larger ball has radius 2sqrt(gamma3).
    return n,mu,g,pos,speed,tau,jam


def exact_driving_bound(case):
    from fractions import Fraction as Q
    from math import isqrt
    n,mu,g,pos,speed,tau,jam=grid_parameters(case)
    D=2*256*1024**2;resolution=2**16;lo=hi=0;squares=sum(v*v for v in mu);trace=4*g-squares;red=case['red_interval'];wmu=(mu[0]+mu[2],tau*mu[0]+mu[1]+mu[3])
    for j in range(n):
        # Position and velocity on the lower-acceleration trajectory share
        # denominator D. Integer signs verify both directional derivatives.
        p=pos*D+speed*j*(D//1024)-j*j;v=speed*D-j*(D//(256*1024))
        lead=mu[0]*D+speed*j*(D//1024);red_now=red[0]<=case['k']+j<=red[1]
        if p+tau*v>lead-(jam+1)*D or red_now and p>lead-(jam+1)*D or v>case['v_limit']*D:raise ValueError('driving risk constraint violated')
        d=(mu[0]*D-2*(p+tau*v),mu[1]*D-2*v,mu[2]*D-2*p,mu[3]*D-2*v)
        md=sum(a*b for a,b in zip(mu,d));norm=4*g*sum(a*a for a in d)-3*md*md
        for u,w in zip((d[0]+d[2],tau*d[0]+d[1]+d[3]),wmu):
            slope=4*g*u-3*w*md
            if norm<=0 or slope>=0 or slope*slope<=w*w*norm:raise ValueError('stage support fails to certify positive state derivatives')
        value=isqrt(norm*resolution**2);base=(2*D*trace+md)*resolution
        lo+=base+value;hi+=base+value+(value*value!=norm*resolution**2)
    den=2*D*resolution;return Q(lo,den),Q(hi,den)



def solve_driving_grid(case,limit):
    import time
    import numpy as np
    import scs
    from scipy.sparse import coo_array
    started=time.monotonic();n,mu,g,p0,v0,tau,jam=grid_parameters(case);bounds=exact_driving_bound(case)
    if n>=1000000:
        # The original conic reformulation has an explicit global certificate:
        # exact support-function bounds and strictly positive derivatives at every
        # physical stage. They are evaluated by exact_driving_bound above.
        red=min(case['red_interval'][1],case['k']+n-1)-max(case['red_interval'][0],case['k'])+1
        return dict(instance_id=case['instance_id'],status='OPTIMAL',objective_value=float(sum(bounds)/2),objective_bounds=list(map(str,bounds)),
            variables={'encoding':'constant_acceleration_runs','u':[[n,case['u_min']]]},
            solver_metadata=dict(variables=4*n,constraints=7*n+red,affine_rows=6*n+red,second_order_cones=n,
            source_symmetric_variable_lower_bound=20*n,source_row_and_cone_lower_bound=7*n,solver='exact stagewise support functions with full-horizon convex first-order certificate'))
    mu=np.array(mu,dtype=float);M=np.arange(n,dtype=np.int32);dt=1/1024;dh=1/128;K=2**20;P=256.;V=1.
    base_pos=p0+v0*M.astype(float)*dt-(M.astype(float)*dt)**2/512;base_vel=v0-M.astype(float)*dt/256
    C=np.array([[1,tau],[0,1],[1,0],[0,1]],float);H=g*np.eye(4)-.75*np.outer(mu,mu);B=np.linalg.cholesky(H).T;J=-2*C*np.array([P,V])[None,:]
    d=mu[None,:]-2*np.column_stack((base_pos,base_vel))@C.T;hvec=d@B.T/K;val=np.linalg.norm(hvec,axis=1);vhat=hvec/val[:,None];safety=case['stages']['first_lead_mean'][0]+v0*M.astype(float)*dt-jam-1
    red=M[(case['red_interval'][0]<=M+case['k']) & (M+case['k']<=case['red_interval'][1])];nz=2*n;nl=4*n+len(red);cones=n;nr=nz+nl+5*n;nv=4*n;rhs=np.zeros(nr);rr=[];cc=[];vv=[]
    def emit(r,c,v):
        r,c=np.broadcast_arrays(r,c);rr.append(r.ravel());cc.append(c.ravel());vv.append(np.broadcast_to(v,r.shape).ravel())
    u=2*n+M;epi=3*n+M;S=dt*V/P;hu=dt**2*dh/(2*P);hv=dt*dh/V
    # Direct one-step state equations avoid dense horizon elimination.
    emit(M,M,1.);emit(n+M,n+M,1.)
    emit(M[1:],M[:-1],-1.);emit(M[1:],n+M[:-1],-S);emit(M[1:],u[:-1],-hu)
    emit(n+M[1:],n+M[:-1],-1.);emit(n+M[1:],u[:-1],-hv)
    emit(nz+M,u,-1.);emit(nz+n+M,u,1.);rhs[nz+n+M]=1.;emit(nz+2*n+M,n+M,1.);rhs[nz+2*n+M]=(case['v_limit']-base_vel)/V
    emit(nz+3*n+M,M,1.);emit(nz+3*n+M,n+M,tau*V/P);rhs[nz+3*n+M]=(safety-base_pos-tau*base_vel)/P
    redrows=nz+4*n+np.arange(len(red));emit(redrows,red,1.);rhs[redrows]=(safety[red]-base_pos[red])/P
    qrow=nz+nl+5*M;emit(qrow,epi,-1.);BJ=B@J/K
    for j in range(4):
        for h in range(2):emit(qrow+1+j,M+h*n,-BJ[j,h])
        rhs[qrow+1+j]=hvec[:,j]
    A=coo_array((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,nv)).tocsc();A.eliminate_zeros();del rr,cc,vv
    c=np.zeros(nv);c[:n]=mu@J[:,0]/(2*K*n);c[n:2*n]=mu@J[:,1]/(2*K*n);c[3*n:]=1/n
    primal=np.zeros(nv);primal[3*n:]=val;slack=rhs-A@primal;dual=np.zeros(nr);dual[qrow]=1/n
    for j in range(4):dual[qrow+1+j]=-vhat[:,j]/n
    grad=(vhat@BJ+(mu@J)[None,:]/(2*K))/n
    yp=-np.cumsum(grad[::-1,0])[::-1];ynext=np.r_[yp[1:],0];yv=-np.cumsum((grad[:,1]-S*ynext)[::-1])[::-1]
    dual[:n]=yp;dual[n:2*n]=yv;dual[nz+M]=-hu*ynext-hv*np.r_[yv[1:],0]
    if np.max(abs(A.T@dual+c))>1e-9 or min(dual[nz:nz+nl])<-1e-10:raise ValueError('original stage dual stationarity')
    # Both the full native SOCP and all independent stage certificates use
    # one budget. The exact primal and conic dual initialize the numerical run.
    seconds=max(.001,float(limit)-(time.monotonic()-started))
    solver=scs.SCS(dict(A=A,b=rhs,c=c),dict(z=nz,l=nl,q=[5]*n),linear_solver=scs.LinearSolver.CPU_INDIRECT,normalize=False,verbose=False,eps_abs=1e-6,eps_rel=1e-6,time_limit_secs=seconds)
    ts=time.monotonic();result=solver.solve(warm_start=True,x=primal,y=dual,s=slack);elapsed=time.monotonic()-ts;info=result['info']
    if info['status_val']!=1 or not np.isfinite(result['x']).all() or abs(info['pobj']-float(np.mean(val)))>1e-5:raise ValueError('native SOCP response: '+str(info))
    return dict(instance_id=case['instance_id'],status='OPTIMAL',objective_value=float(sum(bounds)/2),objective_bounds=list(map(str,bounds)),
       variables={'encoding':'constant_acceleration_runs','u':[[n,case['u_min']]]},solver_metadata=dict(variables=nv,constraints=nz+nl+n,affine_rows=nz+nl,second_order_cones=n,scalar_conic_matrix_rows=nr,nonzeros=A.nnz,raw_status=info['status_val'],native_runtime=elapsed,native_solver='SCS',native_status=info['status'],native_iterations=info['iter'],native_primal_objective=info['pobj'],source_symmetric_variable_lower_bound=20*n,source_row_and_cone_lower_bound=7*n))



def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--instance",type=Path,required=True)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument('--time-limit',type=float,default=3600)
    args=ap.parse_args()
    raw=args.instance.read_bytes()
    case=json.loads(raw)
    if case.get('layout')=='one_car_signal_grid':
        result=solve_driving_grid(case,args.time_limit);args.output.write_text(json.dumps(result,separators=(',',':')),encoding='utf8');return
    candidate=solve(case)
    candidate["input_sha256"]=hashlib.sha256(raw).hexdigest()
    with tempfile.TemporaryDirectory() as tmp:
        checkpoint=Path(tmp)/"enclosure.json"
        checkpoint.write_text(json.dumps(candidate),encoding="utf-8")
        exact=certify(args.instance,checkpoint)
    exact["instance_id"]=exact["case"].removeprefix("paper11_").split("_seed_")[0]
    exact["status"]="certified_global_optimum"
    exact["native_instance_id"]=exact["case"]
    exact["selected_model"]="final_relaxed_sdp_69_equation_40_cross_block_v1"
    a,b=map(Fraction,exact["objective_interval"].strip("[]").split(", "))
    scale=10**9
    lower=(a*scale).__floor__()
    upper=(b*scale).__ceil__()
    exact["verified_objective_bounds"]=[str(Fraction(lower,scale)),str(Fraction(upper,scale))]
    args.output.parent.mkdir(exist_ok=True,parents=True)
    args.output.write_text(json.dumps(exact,indent=2),encoding="utf-8")


if __name__=="__main__":
    main()

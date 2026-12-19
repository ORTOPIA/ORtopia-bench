import argparse,json,pathlib,math,time
import numpy as np
from selected_model_check import check_solution

def evaluate(data,xx,gg,keep=False):
    if not np.all(np.isfinite(xx)) or not np.all(np.isfinite(gg)) or np.max(np.abs(xx))>30 or np.max(np.abs(gg))>15: return math.inf,None
    rp=np.array(data['run_plan']);lp=np.array(data['dwell_plan']);wr=np.array(data['run_disturbance']);wg=np.array(data['dwell_disturbance']);plan=np.array(data['departure_plan']);rate=np.array(data['arrival_rates']);beta=np.array(data['alighting_rates']);S,J=lp.shape
    r=rp+xx+wr;l=lp+gg+wg;a=np.zeros((S,J));d=np.zeros((S,J));a[0]=data['initial_arrivals'];d[0]=a[0]+l[0]
    for s in range(1,S):a[s]=d[s-1]+r[s-1];d[s]=a[s]+l[s]
    previous=np.array(data['previous_departures']);h=np.column_stack((d[:,0]-previous,np.diff(d,axis=1)))
    if np.min(h[:,1:])<data['min_headway']-1e-8 or np.min(h)<0 or np.min(l)<data['min_dwell']-1e-8 or np.min(r[4])<300 or np.max(r[4])>600:return math.inf,None
    n=np.zeros((S,J));b=np.zeros((S,J));q=np.zeros((S,J));m=np.zeros((S,J));p=np.zeros((S,J));cap=data['capacity']
    for j in range(J):
        for s in range(S):
            prev=n[s-1,j] if s else 0.;q[s,j]=beta[s,j]*prev;p[s,j]=rate[s,j]*h[s,j]+(m[s,j-1] if j else 0.)
            b[s,j]=min(p[s,j],cap-prev+q[s,j]);n[s,j]=prev+b[s,j]-q[s,j];m[s,j]=p[s,j]-b[s,j]
    if np.min(l-data['door_seconds']-data['boarding_seconds_per_passenger']*(b+q))<-1e-8:return math.inf,None
    tra=np.zeros((S,J));brk=np.zeros((S,J));acc=np.zeros((S,J));dec=np.zeros((S,J));levels=np.zeros((S-1,J),int)
    for s in range(S-1):
        for j in range(J):
            e=data['running_levels'][s];level=max(i for i,v in enumerate(e['lower_time']) if r[s,j]>=v);levels[s,j]=level
            mass=data['empty_mass_tonnes']+data['passenger_mass_tonnes']*n[s,j]
            tra[s,j]=mass*e['traction_kwh_per_tonne'][level];brk[s+1,j]=mass*e['braking_kwh_per_tonne'][level];acc[s,j]=e['acceleration_seconds'][level];dec[s+1,j]=e['deceleration_seconds'][level]
    out=np.zeros((S,J));direct=np.zeros((S,J));overlaps=[]
    for s in range(S):
        other=S-1-s
        # Broadcasting preserves the row-major (braking train, traction train)
        # priority of the original greedy rule and skips zero-overlap transfers.
        overlap=np.maximum(0.,np.minimum(a[s,:,None],(d[other]+acc[other])[None,:])
                            -np.maximum((a[s]-dec[s])[:,None],d[other,None,:]))
        for j,k in zip(*np.nonzero(overlap>1e-8)):
            duration=float(overlap[j,k])
            value=max(0.,min(data['rho1']*brk[s,j]-out[s,j],
                       data['rho2_kwh_per_second']*duration,tra[other,k]-direct[other,k]))
            out[s,j]+=value;direct[other,k]+=value
            overlaps.append([s,int(j),other,int(k),duration,value])
    sav=np.zeros((S,J));take=np.zeros((S,J));st1=np.zeros((S,J));st2=np.zeros((S,J));after=np.zeros((S,J));rho3=data['charge_efficiency'];rho4=data['discharge_efficiency']
    for s in range(S):
        state=data['initial_storage_kwh']
        for j in range(J):
            st1[s,j]=state;sav[s,j]=min(rho3*max(0,brk[s,j]-out[s,j]/data['rho1']),data['storage_capacity_kwh']-state);state+=sav[s,j];st2[s,j]=state
            take[s,j]=min(rho4*state,max(0,tra[s,j]-direct[s,j]));state-=take[s,j]/rho4;after[s,j]=state
    aux=np.zeros((S,J))
    for s in range(1,S):aux[s]=(data['auxiliary_kw']+data['passenger_auxiliary_kw']*n[s-1])*(a[s]-a[s-1])/3600
    w=data['weights'];F1=w[0]*np.sum((d-plan)**2)+w[1]*np.sum((h[:,1:]-data['planned_headway'])**2)
    prior_m=np.column_stack((np.zeros(S),m[:,:-1]));F2=np.sum(w[2]*.5*rate*h*h+w[3]*prior_m*h);F3=w[4]*np.sum(tra+aux-direct-take);F4=w[5]*(np.sum(xx*xx)+np.sum(gg*gg));value=float(F1+F2+F3+F4)
    if not keep:return value,None
    arrays={'arrival':a,'departure':d,'run':r,'dwell':l,'run_adjustment':xx,'dwell_adjustment':gg,'headway':h,'onboard':n,'boarding':b,'alighting':q,'waiting_before':p,'left_behind':m,'traction':tra,'braking':brk,'immediate_out':out,'immediate_in':direct,'storage_saved':sav,'storage_taken':take,'storage_before':st1,'storage_after_charge':st2,'storage_after_discharge':after,'auxiliary':aux,'levels':levels}
    # Independently check exported state recurrences and domains.
    errors=[];max_error=0.
    def eq(left,right,label):
        nonlocal max_error
        error=abs(float(left)-float(right));max_error=max(max_error,error)
        if error>1e-6*(1+abs(float(left))+abs(float(right))):errors.append(label)
    for s in range(S):
        for j in range(J):
            prev=n[s-1,j] if s else 0.;pm=m[s,j-1] if j else 0.
            eq(d[s,j],a[s,j]+l[s,j],'departure');eq(q[s,j],beta[s,j]*prev,'alighting');eq(p[s,j],rate[s,j]*h[s,j]+pm,'waiting');eq(b[s,j],min(p[s,j],cap-prev+q[s,j]),'boarding');eq(n[s,j],prev+b[s,j]-q[s,j],'onboard');eq(m[s,j],p[s,j]-b[s,j],'left_behind')
            if s:eq(a[s,j],d[s-1,j]+r[s-1,j],'movement')
            eq(st1[s,j],after[s,j-1] if j else data['initial_storage_kwh'],'storage continuity');eq(st2[s,j],st1[s,j]+sav[s,j],'storage charge');eq(after[s,j],st2[s,j]-take[s,j]/rho4,'storage discharge')
            if not -1e-7<=after[s,j]<=data['storage_capacity_kwh']+1e-7 or not -1e-7<=n[s,j]<=cap+1e-7 or tra[s,j]-direct[s,j]-take[s,j]<-1e-7:errors.append('capacity/energy domain')
    eq(np.sum(out),np.sum(direct),'immediate energy balance')
    if np.max(np.abs(xx))>30+1e-8 or np.max(np.abs(gg))>15+1e-8:errors.append('control bounds')
    details={key:v.tolist() for key,v in arrays.items()};details.update(objective_components={'F1_timetable':float(F1),'F2_waiting':float(F2),'F3_energy':float(F3),'F4_control':float(F4)},brake_traction_overlaps=overlaps,validation={'passed':not errors,'maximum_equation_residual':max_error,'issues':errors,'train_count':J,'service_stations':S,'minimum_headway_seconds':float(np.min(h[:,1:])),'maximum_load':float(n.max()),'minimum_storage_kwh':float(after.min()),'grid_energy_kwh':float(np.sum(tra+aux-direct-take))})
    return value,details

def solve(d,limit=3600):
    if d.get('metro_service_encoding')=='continuous_station_operations_v1':
        import continuous_metro
        return continuous_metro.solve(d,limit)
    started=time.time();x=-np.array(d['run_disturbance']);g=-np.array(d['dwell_disturbance']);best,_=evaluate(d,x,g);calls=1
    if not math.isfinite(best):raise ValueError('Compensated nominal timetable is infeasible')
    for sweep in range(2):
        for step in [10.,5.,2.,1.]:
            for which in [0,1]:
                source=x if which==0 else g;bound=30 if which==0 else 15
                candidates=np.ndindex(source.shape)
                if 'operating_trains' in d:
                    # Heuristic coordinate sweeps visit disturbed controls plus a
                    # rotating sample across the entire timetable, including controls
                    # with no disturbance. All feasible controls retain their domains.
                    disturbance=d['run_disturbance'] if which==0 else d['dwell_disturbance']
                    changed=np.flatnonzero(np.asarray(disturbance))
                    offset=(7*sweep+int(step))%source.size
                    dispersed=(np.linspace(0,source.size-1,8,dtype=int)+offset)%source.size
                    sample=sorted(set(changed[(int(step)+sweep)%3::3]).union(dispersed))
                    candidates=(np.unravel_index(index,source.shape) for index in sample)
                for idx in candidates:
                    for sign in [-1,1]:
                        old=source[idx];new=old+sign*step
                        if abs(new)>bound:continue
                        source[idx]=new;v,_=evaluate(d,x,g);calls+=1
                        if v<best-1e-9:best=v
                        else:source[idx]=old
                    if time.time()-started>limit:break
                if time.time()-started>limit:break
            if time.time()-started>limit:break
        if time.time()-started>limit:break
    value,details=evaluate(d,x,g,True)
    result = dict(details,status='feasible_heuristic',objective_value=value,best_bound=None,mip_gap=None,method='bounded coordinate search with source nonlinear passenger/energy evaluation',evaluations=calls,runtime_seconds=time.time()-started)
    result['legacy_validation']=result['validation']
    result['validation']=check_solution(d,result)
    if 'operating_trains' in d:
        count=result['validation']['immediate_flow_variables_checked']
        result['solver_metadata']={'actual_counts':{'variables':count,'constraints':count},
            'count_scope':'Conservative exact count of regenerating train-by-train transfer decisions z and their separately evaluated physical overlap capacity inequalities only.'}
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',required=True);p.add_argument('--output',required=True);p.add_argument('--time-limit',type=float,default=3600);a=p.parse_args();r=solve(json.loads(pathlib.Path(a.instance).read_text('utf-8-sig')),a.time_limit);pathlib.Path(a.output).write_text(json.dumps(r,ensure_ascii=False,indent=2,allow_nan=False),'utf-8')

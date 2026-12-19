import math

def check_solution(d,result,tol=1e-5):
    try:
        v=result['variables'];n=d['sample_size'];m=d['asset_count'];alpha=v['alpha'];theta=v['theta'];z=v['z']
        if len(alpha)!=m or len(theta)!=n or len(z)!=n:return {'passed':False,'reason':'Missing candidate dimensions'}
        beta=v['beta'];l1=v['lambda_1'];l2=v['lambda_2'];w=v['w']
        numbers=alpha+theta+z+[beta,l1,l2,w,result['objective_value']]
        if not all(isinstance(x,(int,float)) and math.isfinite(x) for x in numbers):return {'passed':False,'reason':'Missing/nonfinite candidate'}
        residuals={'alpha_simplex':abs(sum(alpha)-1),'alpha_lower':max(0,-min(alpha)),
                   'untradable':max([abs(a) for a,t in zip(alpha,d['tradable']) if not t]+[0]),
                   'lambda1_domain':max(0,-l1),'theta_domain':max(0,-min(theta)),'z_domain':max(0,-min(z)),
                   'w_domain':max(0,-w,w-1)}
        eps=d['epsilon'];eta=d['eta']
        residuals['first_soc']=max(0,math.hypot(*[2*a for a in alpha],1-w-eps*l1)-(1-w+eps*l1))
        rz=rs=0.
        for i in range(n):
            distance=math.fsum((x-y)**2 for x,y in zip(d['query_side_information'],d['sample_side_information'][i]))
            rhs=eps*theta[i]+eps*distance*l1+eps*l2+.25*eta*eta+eta*beta
            rz=max(rz,abs(z[i]-rhs));a=2*math.fsum(y*a for y,a in zip(d['sample_outcomes'][i],alpha))-2*beta-eta
            rs=max(rs,math.hypot(a,z[i]-w)-(z[i]+w))
        residuals['all_z_definitions']=rz;residuals['all_second_soc']=max(0,rs)
        objective=d['rho']*l1+eps*l2+math.fsum(theta)/n;residuals['objective']=abs(objective-result['objective_value'])
        return {'passed':all(x<=tol for x in residuals.values()),'all_tex_groups_checked':True,'residuals':residuals,'tolerance':tol,
                'SOC_groups':n+1,'prescribed_sets':'Input format: A is the tradability-restricted nonnegative unit simplex, B is R; all beta/lambda2 values remain free','objective_recomputed':objective}
    except (KeyError,ValueError,TypeError,IndexError,OverflowError) as exc:return {'passed':False,'reason':str(exc)}

"""P0450 registered large-instance feasibility checks."""

from itertools import product
import numpy as np

def transitions(a):
    c=a['capacity'];A=a['incidence']
    r=np.array(list(product(*(range(k+1) for k in c))))
    residual=r[:,None,:]-A[None,:,:]
    eligible=np.all(residual>=0,axis=2)
    child=np.ravel_multi_index(np.moveaxis(np.maximum(residual,0),2,0),c+1)
    return eligible,child

def down(x):
    return np.nextafter(x,-np.inf)

def up(x):
    return np.nextafter(x,np.inf)

def ordered_sum(x,direction):
    # IEEE elementwise directed one-ULP padding after EACH addition. Do
    # not rely on BLAS rounding, an unspecified reduction tree, or fsum.
    total=np.zeros(x.shape[0])
    for j in range(x.shape[1]):
        total=direction(total+x[:,j])
    return total

def check(d,a,policy):
    legal,child=transitions(a);n=len(a['fare']);T=d['periods']
    policy=np.asarray(policy)
    if policy.shape!=(T,len(legal)) or policy.dtype!=np.uint32 or n>31 or np.any(policy>=2**n):
        raise ValueError('Invalid action encoding')
    bits=1<<np.arange(n,dtype='uint32')
    lo=np.zeros(len(legal));hi=lo.copy();ambiguous=0
    # Only states reachable from initial capacity by t arrivals matter.
    reached=np.zeros_like(lo,dtype=bool);reached[-1]=True;reach=[]
    for _ in range(T):
        reach.append(reached.copy())
        nxt=reached.copy();nxt[child[legal&reached[:,None]]]=True;reached=nxt
    for t in range(T-1,-1,-1):
        mask=(policy[t,:,None]&bits)!=0
        if np.any(mask&~legal):raise ValueError('Offer includes insufficient inventory')
        sale_lo=np.maximum(0,down(a['fare']+lo[child]))
        sale_hi=up(a['fare']+hi[child])
        gain_lo=down(sale_lo-hi[:,None]);gain_hi=up(sale_hi-lo[:,None])
        if d['arrival_model']=='choice':
            w=mask*a['attraction']
            den_lo=np.maximum(d['outside'],down(d['outside']+ordered_sum(w,down)))
            den_hi=up(d['outside']+ordered_sum(w,up))
            num_lo=ordered_sum(down(w*gain_lo),down)
            num_hi=ordered_sum(up(w*gain_hi),up)
            hurdle_lo=down(num_lo/np.where(num_lo>=0,den_hi,den_lo))
            hurdle_hi=up(num_hi/np.where(num_hi>=0,den_lo,den_hi))
            p_lo=np.maximum(0.,down(down(d['arrival']*w)/den_hi[:,None]))
            p_hi=np.where(mask,up(up(d['arrival']*w)/den_lo[:,None]),0.)
        else:
            hurdle_lo=hurdle_hi=np.zeros(len(lo))
            p_lo=p_hi=mask*a['arrival'][t]
        # If every included g>=G and excluded g<=G then for any alternative
        # its numerator minus G times its denominator is <=0. For independent
        # arrivals the same signs with G=0 certify each separate decision.
        active=reach[t][:,None]&legal
        uncertain=(mask&(gain_lo<hurdle_hi[:,None])) | (~mask&(gain_hi>hurdle_lo[:,None]))
        ambiguous+=int(np.sum(uncertain&active))
        stay_lo=np.maximum(0.,down(1.-ordered_sum(p_hi,up)))
        stay_hi=np.minimum(1.,up(1.-ordered_sum(p_lo,down)))
        lo=np.maximum(0,down(down(lo*stay_lo)+ordered_sum(np.maximum(0.,down(p_lo*sale_lo)),down)))
        hi=up(up(hi*stay_hi)+ordered_sum(np.where(mask,up(p_hi*sale_hi),0.),up))
        lo[~legal.any(axis=1)]=0.;hi[~legal.any(axis=1)]=0.
    if not np.all(np.isfinite([lo[-1],hi[-1]])) or lo[-1]>hi[-1]:
        raise ArithmeticError('Nonfinite or inverted value enclosure')
    return dict(global_optimum_proved=ambiguous==0,ambiguous_action_signs=ambiguous,
                policy_value_lower=float(lo[-1]),policy_value_upper=float(hi[-1]),
                lower_bound=float(lo[-1]),upper_bound=float(hi[-1]) if ambiguous==0 else None)

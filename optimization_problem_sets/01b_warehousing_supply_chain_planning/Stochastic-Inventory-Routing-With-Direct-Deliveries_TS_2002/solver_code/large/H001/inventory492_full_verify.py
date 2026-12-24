"""Check original IRP policy feasibility and Bellman lower/upper inequalities over the whole joint inventory space."""
from fractions import Fraction as F
import numpy as np
from inventory492_verify import fleet,require


def verify(d,lo,hi,policy,S):
    n=len(d['trip']);M=3**n;pows=[3**j for j in range(n)];moves=fleet(d)
    require(lo.shape==hi.shape==policy.shape==(M,) and np.all(lo<=hi) and not np.any((policy<0)|(policy>=M)))
    require(S>0 and S & (S-1)==0)
    moveset=np.zeros(M,bool)
    for pattern in moves:moveset[sum(c*p for c,p in zip(pattern,pows))]=True
    g=F(d['discount']);law=d['joint_demand'];W=sum(ev['weight'] for ev in law);den=g.denominator*W
    C=sum(2*(abs(x-y)+h+p) for x,y,h,p in zip(d['sale'],d['trip_cost'],d['holding'],d['penalty']))
    limit=max(abs(int(lo.min())),abs(int(hi.max())))
    native=S*C*den+limit*W*g.numerator<2**61
    tp='i8' if native else object;lret=np.empty(M,dtype=tp);hret=np.empty(M,dtype=tp)
    for j in range(0,M,65536):
        end=min(M,j+65536);ids=np.arange(j,end,dtype='i4');p=policy[j:end]
        require(np.all(p>=ids) and np.all(moveset[p-ids]))
        states=[ids//v%3 for v in pows];require(all(np.all(p//v%3>=x) for x,v in zip(states,pows)))
        constants=np.zeros(len(ids),dtype='i8');L=np.zeros(len(ids),dtype=tp);H=L.copy()
        for i,x in enumerate(states):constants+=den*(d['sale'][i]-d['trip_cost'][i]-d['holding'][i])*x
        for ev in law:
            flat=np.zeros(len(ids),'i4');loss=np.zeros(len(ids),'i4')
            for i,(x,u) in enumerate(zip(states,ev['units'])):
                flat+=pows[i]*np.maximum(0,x-u);loss+=d['penalty'][i]*np.maximum(u-x,0)
            constants-=g.denominator*ev['weight']*loss
            L+=g.numerator*ev['weight']*lo[flat].astype(tp,copy=False);H+=g.numerator*ev['weight']*hi[flat].astype(tp,copy=False)
        lret[j:end]=L+S*constants.astype(tp,copy=False);hret[j:end]=H+S*constants.astype(tp,copy=False)
    par=np.arange(M,dtype='i4');charges=np.zeros(M,dtype='i8')
    for i,v in enumerate(pows):charges+=(d['sale'][i]-d['trip_cost'][i])*(par//v%3)
    anchor=lret[policy];right=lo.astype(tp)*den+charges.astype(tp)*(den*S)
    require(np.all(anchor>=right))
    shp=(3,)*n;pl=policy.reshape(shp);idx=par.reshape(shp);upper=hret.reshape(shp)
    sup=(hi.astype(tp)*den+charges.astype(tp)*(den*S)).reshape(shp);lower=anchor.reshape(shp)
    unclear=np.zeros(shp,bool);num=0
    for move in moves:
        x=tuple(slice(0,3-v) for v in reversed(move));y=tuple(slice(v,3) for v in reversed(move))
        require(np.all(sup[x]>=upper[y]));unclear[x]|=(pl[x]!=idx[y])&(lower[x]<upper[y]);num+=lower[x].size
    start=sum(k*v for k,v in zip(d['initial'],pows));failed=int(unclear.sum())
    return dict(problem='P0492',full_original_IRP=True,support_states=M,admissible_fleet_transitions_checked=num,
                distinct_action_vectors=len(moves),nonoptimality_unresolved_states=failed,
                proved_global_optimal_policy=failed==0,exact_lower=str(F(int(lo[start]),S)),exact_upper=str(F(int(hi[start]),S)),
                all_state_feasible_policy_subsolution=True,all_policy_Bellman_supersolution=True,dyadic_scale_bits=S.bit_length()-1,
                exact_policy_value_characterization='For the certified feasible stationary policy, its exact value vector is the unique rational solution of (I-discount*P_policy)V=g_policy.')

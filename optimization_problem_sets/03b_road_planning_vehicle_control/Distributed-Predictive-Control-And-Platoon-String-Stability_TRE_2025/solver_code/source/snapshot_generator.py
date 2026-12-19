"""Generate deterministic local MPC snapshots by constructing a feasible prediction before setting bounds."""
from pathlib import Path
from fractions import Fraction as F
import json,hashlib,random,argparse
IDS=[(f'{size}_{i:02}',h,18100+10*h+i) for size,h,count in [('small',10,3),('medium',8,4),('large',16,3)] for i in range(1,count+1)]
def encode(o):
    if isinstance(o,F):return str(o)
    if isinstance(o,dict):return {k:encode(v) for k,v in o.items()}
    if isinstance(o,(list,tuple)):return [encode(v) for v in o]
    return o
def packed(obj):return json.dumps(encode(obj),sort_keys=True,separators=(',',':')).encode()
def frozen(path,data):
    path.parent.mkdir(exist_ok=True,parents=True);raw=(json.dumps(encode(data),sort_keys=True,ensure_ascii=False,indent=2)+'\n').encode()
    if path.exists() and path.read_bytes()!=raw:raise ValueError('freeze mismatch '+str(path))
    if not path.exists():path.write_bytes(raw)
def instance(case,H,seed):
    rng=random.Random(seed);d=rng.choice([F(1,4),F(1,5),F(3,10)]);h=rng.choice([F(5,4),F(3,2),F(7,4)]);V=F(rng.randint(12,21))
    K=[-2,-3];a=F(rng.randint(1,4),40);c=F(rng.randint(1,4),80);rho=a+4*c;zp=a+c;zv=a+2*c
    l=F(rng.randint(4,9));k=F(rng.randint(3,7),10);r=k*d;beta=F(rng.randint(3,8),10)
    E=F(rng.randint(1,5),16);P=F(rng.randint(5,35));leader0=P+l+h*V-E
    qwt=F(rng.choice([1,2,3,5]));rwt=rng.choice([F(1,4),F(1,2),F(1)])
    # Some cases emphasize spacing; others emphasize staying close to the last announced trajectory.
    fscale=([F(1,8),F(1),F(8),F(24)][(int(case[-2:])-1)%4])
    L=[[fscale,fscale/4],[F(0),fscale*F(3,2)]]
    weights=[[sum(L[z][i]*L[z][j] for z in [0,1]) for j in [0,1]] for i in [0,1]]
    data={'metadata':{'instance_id':case,'seed':seed,'size':case.split('_')[0],'scale':H},'t':0,'H':H,'dt':d,'vehicles':[0,1],'edges':[[0,1]],'follower':1,'nearest_neighbor':0,
      'l':l,'h':h,'ki':k,'beta':beta,'actual_state':[P,V],'nominal_state':[P,V],'history':[],
      'own_assumed_state':[[P+j*d*V,V] for j in range(H+1)],'own_assumed_input':[0]*H,
      'neighbor_assumed_state':[[leader0+j*d*V,V] for j in range(H+1)],'neighbor_assumed_slide':[0]*(H+1),
      'disturbance':[0,0],'disturbance_coefficient_source':'undefined; its image of the zero singleton is exactly {0}',
      'K':K,'tube':{'generators':[[1,-1],[1,-2]],'half_widths':[a,c]},
      'Q':qwt*qwt,'R':rwt*rwt,'F':weights,'norm_factor':L}
    data['primitive_sha256']=hashlib.sha256(packed(data)).hexdigest()
    # Last control enforces the full terminal sliding equality, including the H-th error.
    b=-(1+(H+1)*r)*E/((1+r)*h*d)
    assert b<0 and V+d*b>0
    witness=[F(0)]*(H-1)+[b]
    eps=abs(b)/16;q=((1+2*r)*h*d+(1+r)*d*d)/((1+r)*h*d)
    interior=[F(0)]*(H-2)+[-eps,b+q*eps]
    dp=F(rng.randint(2,6),8);dv=F(rng.randint(2,6),16)
    data.update(actual_input=[b-rho,-b+rho],actual_state_bounds=[[P-zp-dp,P+H*d*V+zp+dp],[V+d*b-zv,V+zv+dv]],
      generation_witness={'u':witness,'strict_alternate':interior,'terminal_spacing_error':-H*r*E/(1+r),'terminal_sliding':0,
      'witness_feasible_local_cost':qwt*E*(H+r*H*(H+1)/2)+rwt*abs(b),'location':'input lower bound on final control and velocity lower bound at H'})
    return data

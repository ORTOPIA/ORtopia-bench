"""Public design domain, GP features and deterministic continuous-domain lower certificates."""
from fractions import Fraction as F
import hashlib,io,json
from pathlib import Path
from zipfile import ZipFile,ZipInfo
import numpy as np

PARENT='870a2bf84b5b0b1edafaf371000f45f88d2cddd21be6651793adb151e5b67cfa'
METHOD='parallel_value_only_qei_and_global_envelope'
SCOPE='full_continuous_deterministic_black_box_minimum'
H=16


def manifest(smoke=False):
    n=96 if smoke else 1_000_003
    return dict(problem='P0537',case='SMOKE' if smoke else 'H001',pairs=n,resource=2*n//5,batch=4,query_budget=16 if smoke else 256,
                variables=2*n,constraints=n+1,observations_prior_to_search=0,
                public_coefficient_envelopes=[40,40,60],surrogate_standard_deviation=[13,13,22],design_witness_scale=H,
                domain='Nonnegative continuous design allocations (u_i,v_i), pair capacities u_i+v_i<=1, shared budget sum(u_i+v_i)<=K.',
                mean='Two heterogeneous linear costs per site plus public coupling times u_i*v_(i+1 mod n).',
                prior='Centered GP with independent feature weights for u_i, v_i, and u_i*v_(i+1), of standard deviations 13,13,22. It is a search prior. The frozen realization uses bounded rounded normal residuals; an exact cancellation of a ring-edge coefficient is adjusted by one unit so every neighboring pair interacts.',
                scope=SCOPE,source_difference='Retains the continuous outer deterministic objective and noiseless scalar parallel-batch interface. Changes the synthetic low-rank affine realization to a connected, nonlinear full-rank interaction field. Public uniform coefficient envelopes are supplied for certified bounds, with the realized coefficients held by a separate value provider. The search restricts proposed designs to dyadic coordinates; the bound covers the entire original continuous feasible domain.',
                evaluation_budget_difference='The large restoration allocates 256 new noiseless queries, in synchronous batches of four, to permit sequential decisions after observing earlier parallel experiments.',
                frozen_parent_sha256=PARENT)


def public(d):
    rng=np.random.default_rng(5370001);n=d['pairs']
    return dict(linear=rng.integers(-208,-127,(n,2),dtype='i2'),coupling=rng.integers(-24,25,n,dtype='i2'))


def archive(path,arrays):
    with ZipFile(path,'w') as z:
        for k,v in sorted(arrays.items()):
            buf=io.BytesIO();np.lib.format.write_array(buf,v,version=(1,0),allow_pickle=False)
            info=ZipInfo(k+'.npy');info.create_system=0;info.external_attr=0o600<<16;z.writestr(info,buf.getvalue())


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def baseline(d,a):
    n=d['pairs'];kk=d['resource'];rows=np.arange(n);choice=np.argmin(a['linear'],axis=1)
    # Integer index resolves equal public costs consistently on both platforms.
    rank=a['linear'][rows,choice].astype('i8')*n+rows;chosen=np.argpartition(rank,kk-1)[:kk]
    x=np.zeros((n,2),'u1');x[chosen,choice[chosen]]=H;return x


def mutate(x,recipe):
    out=x.copy();n=len(out);start=int(recipe['start']);width=int(recipe['width']);seed=int(recipe['seed']);power=int(recipe['power']);mode=int(recipe['mode'])
    if not (0<=start<n and 1<=width<=n-start and 1<=power<=16 and 0<=mode<=3 and 0<=seed<2**32):raise ValueError('Invalid public query recipe')
    part=out[start:start+width];rng=np.random.default_rng(seed);ix=rng.choice(width,max(1,width*power//16),replace=False)
    if mode in (0,2):part[ix]=part[np.roll(ix,1)]
    if mode in (1,2,3):
        amount=part[ix].sum(axis=1,dtype='u2')
        if mode==3:val=np.where(part[ix,0]>0,0,amount)
        else:val=(rng.integers(0,17,len(ix),dtype='i2')*amount)//16
        part[ix,0]=val;part[ix,1]=amount-val
    return out


def features(x):
    u=x[:,0].astype('i2');v=x[:,1].astype('i2')
    return np.array([H*u,H*v,u*np.roll(v,-1)],dtype='i2')


def public_value(a,ft):
    return int((a['linear'][:,0].astype('i4')*ft[0]).sum(dtype='i8')+(a['linear'][:,1].astype('i4')*ft[1]).sum(dtype='i8')+
               (a['coupling'].astype('i4')*ft[2]).sum(dtype='i8'))


def design_ok(d,x):
    return x.dtype.kind in 'ui' and x.shape==(d['pairs'],2) and x.min()>=0 and (x.sum(axis=1,dtype='i4')<=H).all() and int(x.sum(dtype='i8'))<=d['resource']*H


def envelope(d,a,ft,observed,k,split,gradient=False):
    if not 0<=k<=8 or split.shape!=(d['pairs'],) or split.dtype.kind not in 'iu' or split.min()<0 or split.max()>16:raise ValueError('Invalid envelope witness')
    # All coefficients below are exact integer multiples of 1/(8 H²). For
    # each feature t in [0,1], uniform residual |theta|<=M implies
    # theta*(t-z) >= -M*(z+(1-2z)*t), z=(k/8)*observed_feature.
    n=d['pairs'];S=8*H*H;w=split.astype('i8');ff=ft.astype('i8');caps=d['public_coefficient_envelopes']
    constant=k*(observed-public_value(a,ft))-sum(int(c)*k*int(f.sum()) for c,f in zip(caps,ff))
    u=(a['linear'][:,0].astype('i8')*S-caps[0]*S+2*caps[0]*k*ff[0])*16
    v=(a['linear'][:,1].astype('i8')*S-caps[1]*S+2*caps[1]*k*ff[1])*16
    edge=a['coupling'].astype('i8')*S-caps[2]*S+2*caps[2]*k*ff[2]
    # Negative interaction: uv<=u and uv<=v. Positive interaction:
    # uv>=0 and uv>=u+v-1. The convex combination is valid over the full box.
    u+=w*edge;right=np.where(edge<0,16-w,w)*edge;v+=np.roll(right,1)
    constant=16*constant-int((w*np.maximum(edge,0)).sum(dtype='i8'))
    best=np.minimum(u,v);K=d['resource'];idx=np.argpartition(best,K-1)[:K];used=idx[best[idx]<0]
    val=F(constant+int(best[used].sum(dtype='i8')),16*S)
    if not gradient:return val
    xu=np.zeros(n,'i1');xv=np.zeros(n,'i1');left=u[used]<=v[used];xu[used[left]]=1;xv[used[~left]]=1
    a0=np.roll(xv,-1);slope=np.where(edge<0,xu-a0,xu+a0-1)*np.sign(edge)
    return val,slope.astype('i1')

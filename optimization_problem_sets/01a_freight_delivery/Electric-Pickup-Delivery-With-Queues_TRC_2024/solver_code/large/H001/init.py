from pathlib import Path
import numpy as np,json,collections
p=Path(__file__).resolve().parents[3]
d=p/'data_instances/large/H001'
a=np.load(d/'data.npz')
site=a['site']
xy=a['site_xy']
early=a['early'];late=a['late'];dur=a['service'];weight=a['change']
c=np.ceil(10*np.hypot(*np.moveaxis(xy[:,None,:]-xy[None,:,:],2,0))).astype('i4')
D=c[site[:,None],site]
n=478;X=65;B=235;Q=12
ncs=24;nt=7
pick=np.arange(1,n+1);drop=pick+n
cs=np.arange(99,123)
f=np.r_[0,cs]
dmin=c[:,cs].min(axis=1)
dd=c[site[pick],site[drop]]

import os,sys,time,json,hashlib
from pathlib import Path as P
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMBA_NUM_THREADS','OMP_NUM_THREADS'):os.environ[k]='1'
import numpy as np
from numba import njit
root=P(__file__).resolve().parents[2]
src=root/'inputs31/P0145-large'
assert hashlib.sha256((src/'instance.json').read_bytes()).hexdigest()=='26ffc8033af97558d7926f12a34bf7ce8a14e8612ee97338138b44ca8571e8e6'
assert hashlib.sha256((src/'data.npz').read_bytes()).hexdigest()=='5d2aece9a1f9378aa992f84d4164868ae7374bafdf7ef334b04cab70940679a4'
d=json.loads((src/'instance.json').read_bytes());a=dict(np.load(src/'data.npz'))
S=10**6;N=d['customers'];K=d['vehicles'];T=1000

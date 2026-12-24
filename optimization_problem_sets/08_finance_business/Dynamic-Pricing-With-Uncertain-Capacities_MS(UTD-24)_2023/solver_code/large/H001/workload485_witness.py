from array import array
from fractions import Fraction as F
from pathlib import Path
from zipfile import ZipFile
import ast,math,struct,sys
Q=1<<22
C=1024
KEYS=('intercept','linear','curvature','service','lead','variability','ring','cross','next','expedite_ratio')

def check(test):
    if not test:raise ValueError('Market or workload certificate failed')

def vector(z,key,n):
    with z.open(key+'.npy') as f:
        check(f.read(8)==b'\x93NUMPY\x01\x00');k,=struct.unpack('<H',f.read(2));check(k<1024)
        check(ast.literal_eval(f.read(k).decode('ascii'))==dict(descr='<i4',fortran_order=False,shape=(n,)))
        v=array('i');v.frombytes(f.read(4*n));check(not f.read(1) and v.itemsize==4 and len(v)==n)
    if sys.byteorder!='little':v.byteswap()
    return v


"""P0467 registered large-instance feasibility checks."""

from array import array
import ast, struct, sys

def check(test):
    if not test:raise ValueError('Market or workload certificate failed')

def vector(z,key,n):
    with z.open(key+'.npy') as f:
        check(f.read(8)==b'\x93NUMPY\x01\x00');k,=struct.unpack('<H',f.read(2));check(k<1024)
        check(ast.literal_eval(f.read(k).decode('ascii'))==dict(descr='<i4',fortran_order=False,shape=(n,)))
        v=array('i');v.frombytes(f.read(4*n));check(not f.read(1) and v.itemsize==4 and len(v)==n)
    if sys.byteorder!='little':v.byteswap()
    return v

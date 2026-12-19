"""P0527 registered large-instance feasibility checks."""

from array import array
import ast
import struct
import sys

def require(ok):
    if not ok:raise ValueError('Price certificate audit failed')

def vector(z,name,code,tag):
    item=z.getinfo(name+'.npy');require(item.file_size<4000000)
    with z.open(item) as f:
        require(f.read(8)==b'\x93NUMPY\x01\x00');length,=struct.unpack('<H',f.read(2));require(length<1024)
        hdr=ast.literal_eval(f.read(length).decode('ascii'));values=array(code);values.frombytes(f.read())
        require(hdr==dict(descr=tag,shape=(len(values),),fortran_order=False))
    if sys.byteorder!='little':values.byteswap()
    return values

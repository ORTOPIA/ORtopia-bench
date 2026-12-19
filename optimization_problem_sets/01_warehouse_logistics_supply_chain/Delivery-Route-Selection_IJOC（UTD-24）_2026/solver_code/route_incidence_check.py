"""Exact compressed sparse columns for the binary customer-route incidence matrix."""
import base64
import zlib
import numpy as np


def encode(vector, dtype):
    vector=np.ascontiguousarray(vector,dtype=np.dtype(dtype))
    return base64.b64encode(zlib.compress(vector.tobytes(),level=4)).decode('ascii')


def decode_column_data(data):
    enc=data['sparse_route_data']
    if enc.get('encoding')!='csc-index-v1' or enc.get('byte_order')!='little' or enc.get('compression')!='zlib+base64':
        raise ValueError('Unknown route incidence encoding')
    n=enc['customer_count'];nr=enc['route_count']
    if type(n)!=int or type(nr)!=int or n<1 or nr<1:raise ValueError('Invalid route dimensions')
    def read(name,limit,dtype):
        # Limit decompressed bytes to the declared scalar count.
        size=np.dtype(dtype).itemsize;decoder=zlib.decompressobj();raw=decoder.decompress(base64.b64decode(enc[name],validate=True),size*limit+1)
        if len(raw)!=size*limit or decoder.unconsumed_tail or decoder.unused_data or not decoder.eof:
            raise ValueError('Compressed route table size does not match '+name)
        return np.frombuffer(raw,dtype)
    lengths=read('route_lengths',nr,'u1')
    if not np.all((lengths>=1)&(lengths<=5)):raise ValueError('Expected one to five distinct customers per route')
    indptr=np.empty(nr+1,dtype=np.int32);indptr[0]=0;np.cumsum(lengths,dtype=np.int32,out=indptr[1:])
    if indptr[-1]!=int(lengths.sum(dtype=np.int64)):raise ValueError('Index exceeds the supported signed 32-bit range')
    indices=read('customer_indices',int(indptr[-1]),'<i4');prices=read('route_costs_in_thousandths',nr,'<u2')
    if np.any(indices<0) or np.any(indices>=n):raise ValueError('Customer outside the supplied index set')
    for pos in range(1,5):
        here=indptr[:-1][lengths>pos]
        for earlier in range(pos):
            if np.any(indices[here+earlier]==indices[here+pos]):raise ValueError('Duplicate customer within route')
    return n,nr,indptr,indices,prices


def check_canonical(data,candidate,tolerance=1e-5):
    from scipy.sparse import csc_matrix
    try:
        n,nr,ip,ix,c=decode_column_data(data)
        values=candidate['variables']['lambda']
        if isinstance(values,dict):
            def route_name(key):
                if key.startswith('r'):return int(key[1:])
                if key.startswith('lambda[') and key.endswith(']'):return int(key[7:-1])
                return int(key)
            if len(values)!=nr:return dict(passed=False,reason='Incomplete route decisions')
            x=np.full(nr,np.nan)
            for k,v in values.items():
                i=route_name(k)
                if not 0<=i<nr or np.isfinite(x[i]):return dict(passed=False,reason='Extraneous or duplicate route')
                x[i]=v
        else:x=np.asarray(values,dtype=float)
        if x.shape!=(nr,) or not np.isfinite(x).all():raise ValueError('Expected one finite decision per route')
        matrix=csc_matrix((np.ones(len(ix),dtype=np.uint8),ix,ip),shape=(n,nr))
        worst=max(0.,float(np.max(-x)),float(np.max(x-1)),float(np.max(abs(x-np.rint(x)))),float(np.max(abs(matrix@x-1))))
        objective=float(x@c/1000.)
        if candidate.get('objective_value') is not None:
            given=float(candidate['objective_value'])
            if not np.isfinite(given):raise ValueError('Nonfinite objective')
            worst=max(worst,abs(given-objective))
        return dict(passed=bool(worst<=tolerance),max_violation=worst,objective_recomputed=objective,variables_checked=nr,rows_checked=n)
    except (KeyError,TypeError,ValueError,IndexError,OverflowError) as exc:
        return dict(passed=False,error=str(exc))

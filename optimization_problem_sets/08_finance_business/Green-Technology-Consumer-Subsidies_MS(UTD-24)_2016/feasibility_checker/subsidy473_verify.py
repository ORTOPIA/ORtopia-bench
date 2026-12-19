"""P0473 registered large-instance feasibility checks."""

from array import array
import ast
import json
import struct
import sys
from zipfile import ZipFile

Q = 1 << 20

SCALE = 1 << 46

COUNT = 1_000_003

def vector(z, name, code, tag, n):
    with z.open(name+'.npy') as f:
        if f.read(8) != b'\x93NUMPY\x01\x00':
            raise ValueError('Unexpected NPY version')
        header_length, = struct.unpack('<H', f.read(2))
        if header_length > 1024:
            raise ValueError('Oversized NPY header')
        header = ast.literal_eval(f.read(header_length).decode('ascii'))
        if header != dict(descr=tag, shape=(n,), fortran_order=False):
            raise ValueError('Wrong dimensions or dtype for '+name)
        values = array(code)
        raw = f.read(n*values.itemsize+1)
        if len(raw) != n*values.itemsize:
            raise ValueError('Invalid byte count for '+name)
        values.frombytes(raw)
        if sys.byteorder != 'little':
            values.byteswap()
        return values

def ceilings(num, den):
    return -(-num//den)

def certify(A, c, a, b, quota, sales, dual):
    n = len(A)
    if n < 3 or n%2 == 0 or any(len(z) != n for z in (c, a, b, quota, sales, dual)):
        raise ValueError('Coverage ring must be odd and at least three sites')
    lower = upper = 0
    min_slack = None
    for i in range(n):
        Ai, ci, at, bt = A[i], c[i], a[i], b[i]
        s, lam, u = sales[i], dual[i], ci*Q
        nxt = (i+1)%n
        slack = s+sales[nxt]-quota[i]
        if min(s, lam, slack) < 0 or at <= 0 or bt <= 0 or ci <= 0:
            raise ValueError('Infeasible policy or dual vector')
        h, j = 3*(at+2*bt), 4*bt   # H=h/192, J=j/192.
        if (32*(Ai-u)<12*(at+bt)*Q or 4*h+12*j >= 2*192*ci
                or 2*h >= 2*192*ci):
            raise ValueError('Supplier or strong-convexity hypothesis failed')
        P = u+s
        P3 = P**3
        P4 = P3*P
        den = Q*192*P3
        rn = (u+2*s-Ai)*192*P3+Q*(h*u*u*P-j*u**3)
        if rn < 0:
            raise ValueError('Negative market rebate')
        cn = SCALE*s*rn
        cd = Q*den
        upper += ceilings(cn, cd)
        gn = (rn*P+s*(384*P4+Q*(-2*h*u*u*P+3*j*u**3))
              -(lam+dual[i-1])*192*P4)
        gd = Q*192*P4
        grad = ceilings(abs(gn)*SCALE, gd)
        lower += cn//cd - ceilings(SCALE*lam*slack, Q*Q) - ceilings(grad*grad, 4*SCALE)
        min_slack = slack if min_slack is None else min(min_slack, slack)
    if lower > upper:
        raise ArithmeticError('Crossed interval')
    return dict(variables=n, constraints=n, lower_ticks=lower, upper_ticks=upper, scale=SCALE,
                min_coverage_slack_ticks=min_slack, verified_supplier_responses=n,
                strong_convexity_modulus=2, global_optimum_proved=lower==upper)

def verify(folder, solution='solution.npz'):
    d = json.loads((folder/'instance.json').read_bytes())
    n = d['markets']
    if (n != (COUNT if d['case']=='H001' else 17) or d['problem'] != 'P0473'
            or d['case'] not in ('H001', 'SMOKE') or d['price_quantity_scale'] != Q
            or d['noise_scale'] != 32 or d['subsidy_decisions'] != n or d['coverage_rows'] != n):
        raise ValueError('Unknown case or units')
    with ZipFile(folder/'data.npz') as z:
        A = vector(z, 'intercept_ticks', 'i', '<i4', n)
        c, a, b = (vector(z, k, 'B', '|u1', n) for k in ('unit_cost', 'shock_linear', 'shock_quadratic'))
        quota = vector(z, 'quota_ticks', 'i', '<i4', n)
    with ZipFile(folder/solution) as z:
        sales, dual = (vector(z, k, 'q', '<i8', n) for k in ('sales_ticks', 'dual_ticks'))
    return certify(A, c, a, b, quota, sales, dual)

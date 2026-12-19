"""Certified price, path and value for the bounded-uniform A115 inventory model."""
import argparse
import hashlib
import json
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


def ceil(value):
    return -((-value.numerator) // value.denominator)


def mul_bounds(x, y):
    products = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
    return min(products), max(products)


def series_step(centers, h, degree, grid):
    """Enclose each Taylor coefficient in the local coordinate z=(x-x0)/h."""
    coef = [[(c,c)] for c in centers]
    for n in range(degree):
        previous_lo = previous_hi = 0
        den = h.denominator*(n+1)*grid
        for row in coef:
            lo = hi = 0
            for j in range(n+1):
                low, high = mul_bounds(row[j], row[n-j])
                lo += low
                hi += high
            lower = (previous_lo-hi)*h.numerator // den
            upper = -((-(previous_hi-lo)*h.numerator) // den)
            row.append((lower,upper))
            previous_lo, previous_hi = lo,hi
    return coef


def propagate(q, x, degree, bits):
    grid = 1 << bits
    centers = [grid]*q
    radius = 0
    path = [[0,0] for _ in range(q)]
    steps = max(1,ceil(8*x))
    h = x/steps
    remainder = ceil(grid*(2*h)**(degree+1)/(1-2*h))
    for _ in range(steps):
        coefficients = series_step(centers, h, degree, grid)
        old_radius = radius
        for k,row in enumerate(coefficients):
            lower = max(0,sum(lo for lo,_ in row)-remainder)
            upper = min(grid,sum(hi for _,hi in row)+remainder)
            if not 0<=lower<=upper<=grid:
                raise ArithmeticError('Empty flow enclosure')
            centers[k]=(lower+upper)//2
            radius+=max(centers[k]-lower,upper-centers[k])
            # The true input-centre perturbation at every z in [0,1] has
            # 1-norm at most old_radius/grid by contraction of the exact flow.
            integ_lo=sum(Fraction(lo,j+1) for j,(lo,_) in enumerate(row))
            integ_hi=sum(Fraction(hi,j+1) for j,(_,hi) in enumerate(row))
            low_increment=h*(integ_lo-remainder-old_radius)
            high_increment=h*(integ_hi+remainder+old_radius)
            path[k][0]+=max(0,low_increment.numerator//low_increment.denominator)
            path[k][1]+=min(ceil(h*grid),ceil(high_increment))
    return centers,radius,path,grid,steps


def json_number(x):
    if type(x) not in (int,Decimal):
        raise ValueError('Expected an exact finite JSON number')
    return Fraction(x)


def interval(lower,upper):
    if lower>upper:
        raise ArithmeticError('Reversed interval')
    try:
        display=float(Fraction(lower+upper,2))
    except OverflowError:
        display=None
    return {'lower':str(lower),'upper':str(upper),'display_midpoint':display}


def solve(data, degree=22, bits=100):
    q=data['q']
    t,rate=map(json_number,(data['t'],data['lambda']))
    law=data['valuation']
    if law['family']!='uniform' or type(q) is not int or q<1 or t<0 or rate<=0:
        raise ValueError('Expected positive integer stock, bounded uniform, t>=0 and lambda>0')
    low,high=map(json_number,(law['lower'],law['upper']))
    if not 0<=low<high or 2*low>high:
        raise ValueError('This solution requires 0 <= 2*lower <= upper, with positive width')
    if not 1<=degree<=100 or not 16<=bits<=512:
        raise ValueError('Unsupported certificate precision')
    width=high-low
    x=rate*t*high/(4*width)
    center,error,path,grid,steps=propagate(q,x,degree,bits)
    levels=[]
    stock_value=Fraction(0)
    for k,(c,(i_lo,i_hi)) in enumerate(zip(center,path),start=1):
        stock_value+=high*(1-Fraction(c,grid))
        error_value=high*error/grid
        lo_u=max(Fraction(0),Fraction(c-error,grid))
        hi_u=min(Fraction(1),Fraction(c+error,grid))
        levels.append({'stock':k,
            'value':interval(max(0,stock_value-error_value),min(k*high,rate*t*(high+low)/2,stock_value+error_value)),
            'initial_price':interval(high*(1-hi_u/2),high*(1-lo_u/2)),
            'initial_purchase_probability':interval(high*lo_u/(2*width),high*hi_u/(2*width)),
            'Pi_at_zero':interval(-2*Fraction(i_hi,grid)/rate,-2*Fraction(i_lo,grid)/rate)})
    return {'paper':52,'claim':'certified_bounds_on_continuous_global_optimum',
            'family':'uniform','stock':q,'q0_value':'0','levels':levels,
            'certificate':{'degree':degree,'dyadic_fraction_bits':bits,'rational_subintervals':steps,
                           'normalized_horizon':str(x),'final_l1_radius':str(Fraction(error,grid))},
            'scope':'All admissible A115 paths, for 0 <= 2*lower <= upper and upper>lower. Certified enclosures of the exact continuous-time optimum, start price and attaining path integral. The action formula applies at every stock and every remaining time, with zero demand at stock zero.',
            'normal_pipeline_published':False}


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--instance',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--degree',type=int,default=22)
    args=p.parse_args()
    raw=args.instance.read_bytes()
    result=solve(json.loads(raw,parse_float=Decimal),degree=args.degree)
    result['input_sha256']=hashlib.sha256(raw).hexdigest()
    result['solver_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')

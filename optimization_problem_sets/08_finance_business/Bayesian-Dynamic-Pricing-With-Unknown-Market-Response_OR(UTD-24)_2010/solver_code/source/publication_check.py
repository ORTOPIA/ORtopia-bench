"""Check a submitted policy or certificate using this problem's mathematical verifier."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def check(instance_path, solution_path):
    with tempfile.TemporaryDirectory() as directory:
        report_path = Path(directory) / "verification.json"
        command = [sys.executable, "-B", str(Path(__file__).with_name('check_feasibility.py')),
                   "--instance", str(Path(instance_path).resolve()), "--solution",
                   str(Path(solution_path).resolve()), "--output", str(report_path)]
        result = subprocess.run(command, capture_output=True)
        if not report_path.is_file():
            return {"passed": False, "error": "The mathematical verifier did not produce a report"}
        with report_path.open(encoding="utf-8") as stream:
            report = json.load(stream)
        if result.returncode and report.get("passed") is True:
            return {"passed": False, "error": "The verifier did not complete successfully"}
        return report


from fractions import Fraction
from decimal import Decimal, localcontext
import base64
import zlib
import numpy as np


PRICE_SCALE = 1 << 27
EXP_SCALE = 1 << 30
INT_EXP_SCALE = 10**40
BAND = Fraction(1, 1 << 20)
TIGHT_GAMMA_PROFILE = "centered_gamma_chernoff_adaptive_v2"
POLICY_NAME = 'stock_indexed_stationary_price'


def decode_stock(actions, count):
    """Decode one independently editable price per remaining inventory, in units of r."""
    if actions.get('price_scale') != PRICE_SCALE:
        raise ValueError('unknown price units')
    if actions.get('encoding') == 'list_of_integer_ticks':
        values = actions['price_ticks']
        if len(values) != count or any(type(i) is not int for i in values):
            raise ValueError('wrong price table')
        ticks = np.asarray(values, dtype=np.int64)
    elif actions.get('encoding') == 'base64_zlib_little_endian_int64_first_differences':
        packed = base64.b64decode(actions['price_ticks'], validate=True)
        obj = zlib.decompressobj()
        raw = obj.decompress(packed, 8*count+1)
        if len(raw) != 8*count or not obj.eof or obj.unused_data or obj.unconsumed_tail:
            raise ValueError('incomplete or trailing stock controls')
        ticks = np.cumsum(np.frombuffer(raw, dtype='<i8'), dtype=np.int64)
    else:
        raise ValueError('unknown price encoding')
    if not count or min(ticks.min(), ticks.max()) < PRICE_SCALE or ticks.max() > 64*PRICE_SCALE:
        raise ValueError('this Bellman certificate expects prices in [r,64r]')
    return ticks


def exp_interval(power, scale):
    # The input has a terminating dyadic decimal, including all 27 fractional bits.
    # Decimal.exp is correctly rounded. Adjacent representable numbers enclose
    # the exact exponential; all conversion to integer endpoints is rational.
    with localcontext() as ctx:
        ctx.prec = 80
        x = (Decimal(-power.numerator)/Decimal(power.denominator)).exp()
        lo, hi = Fraction(x.next_minus())*scale, Fraction(x.next_plus())*scale
    return lo.numerator//lo.denominator, -(-hi.numerator//hi.denominator)


def _stock_mul_44(x, multiplier, upper):
    half = 1<<22
    x_hi,x_lo = x>>22,x&(half-1)
    m_hi,m_lo = divmod(multiplier,half)
    bottom = x_lo*m_lo
    middle = x_hi*m_lo+x_lo*m_hi+(bottom>>22)
    top = x_hi*m_hi+(middle>>22)
    if upper:
        top += ((middle&(half-1)) | (bottom&(half-1))) != 0
    return top


def stock_bounds(ticks, alpha, r, shape, rate, profile=None):
    """Prove a policy lower bound and an unrestricted posterior-feedback upper bound."""
    norm = shape/(alpha*rate)
    if profile is None:
        band = BAND
        probability = 1/(shape*band**2)
        tail_expectation = norm*(probability+1/(shape*band))
    elif profile in ("centered_gamma_chernoff_2pow30_v1",TIGHT_GAMMA_PROFILE):
        # Gamma Chernoff exponents: x-log(1+x) >= x^2/(2(1+x))
        # for the upper tail; -x-log(1-x) >= x^2/2 for the lower tail.
        # e >= 2 permits an exact dyadic probability bound.
        for power in (range(34,19,-1) if profile == TIGHT_GAMMA_PROFILE else (30,)):
            band = Fraction(1, 1 << power)
            exponent = shape*band**2/(2*(1+band))
            if exponent>=65:
                break
        bits = min(96, exponent.numerator//exponent.denominator-1)
        if bits < 1 or shape < 1:
            raise ValueError('Gamma concentration does not support this certificate')
        probability = Fraction(1, 1 << bits)
        # E[L 1_tail] <= E[L] P_tail + sqrt(Var[L] P_tail).
        # Variance divided by squared mean equals 1/shape <= 1.
        tail_expectation = norm*(probability+Fraction(1, 1 << (bits//2)))
    else:
        raise ValueError('Unrecognized Gamma bound profile')
    low_rate, high_rate = norm*(1-band), norm*(1+band)
    if not 0 < probability < 1:
        raise ValueError('a tighter prior is needed for this certificate')
    # Split the integer part first to retain relative precision even at large prices.
    integers = ticks // PRICE_SCALE
    frac = ticks % PRICE_SCALE
    exp_scale = 1<<44 if profile == TIGHT_GAMMA_PROFILE else EXP_SCALE
    value_scale = 1<<20 if profile == TIGHT_GAMMA_PROFILE else 1
    lo = np.full(len(ticks), exp_scale, dtype=np.int64)
    hi = lo.copy()
    for bit in range(PRICE_SCALE.bit_length()-1):
        mask = (frac & (1 << bit)) != 0
        a,b = exp_interval(Fraction(1 << bit, PRICE_SCALE), exp_scale)
        if profile == TIGHT_GAMMA_PROFILE:
            # Exact products in base 2^22 avoid 64-bit overflow.
            lo[mask] = _stock_mul_44(lo[mask],a,False)
            hi[mask] = _stock_mul_44(hi[mask],b,True)
        else:
            lo[mask] = lo[mask]*a//exp_scale
            hi[mask] = (hi[mask]*b + exp_scale-1)//exp_scale
    parts = [exp_interval(Fraction(i), INT_EXP_SCALE) for i in range(int(integers.max())+1)]
    drift_scale = 10**12
    drift = drift_scale
    weight = exp_scale*INT_EXP_SCALE
    base = weight*low_rate.denominator
    denom = weight*high_rate.denominator
    numer = PRICE_SCALE*drift_scale*high_rate.numerator
    value = potential = 0
    # Avoid four million-object boxed lists on the large cases.
    for start in range(0,len(ticks),16384):
        end = start+16384
        rows = zip(*(values[start:end].tolist() for values in (ticks,integers,lo,hi)))
        for p,i,a,b in rows:
            el, eh = parts[i]
            sale = low_rate.numerator*a*el
            # Independent exponential holding time to the next unit sale at this fixed price.
            value = sale*(value+p*value_scale)//(base+sale)
            potential += p-PRICE_SCALE
            if potential <= 0:
                raise ValueError('nonpositive candidate Bellman supersolution')
            div = denom*potential
            # At known high_rate, sup_p exp(-p)*(p-Delta) = exp(-1-Delta).
            # Given W_k=sum_{j<=k}(p_j-1), c>=1 and nonnegative increments,
            # c*W_k >= high_rate*exp(-p_k) implies V*_k <= c*W_k.
            drift = max(drift, (numer*b*eh + div-1)//div)
    lower = r*(1-probability)*Fraction(value, PRICE_SCALE*value_scale)
    # Chebyshev for the central band; on its complement use unlimited inventory
    # revenue <= lambda*r/alpha (a deliberately looser bound than lambda*r/(e*alpha)).
    # Cauchy-Schwarz gives E[(lambda-mu)1_bad] <= mu/(shape*BAND).
    upper = r*(Fraction(drift*potential, drift_scale*PRICE_SCALE) + tail_expectation)
    return lower, upper



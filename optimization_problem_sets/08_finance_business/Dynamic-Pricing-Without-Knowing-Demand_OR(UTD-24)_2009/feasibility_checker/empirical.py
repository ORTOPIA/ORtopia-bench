"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F
from decimal import Decimal as D, localcontext


def verify_calendar(c, decisions):
    """Certify the submitted guarantee on the registered 16-stage price table.

    At each point of the 2**34 uniform time grid, use the column for sales
    strictly before that time (0..3). Keep this quote until the next grid
    point. The store closes immediately on the fourth sale.
    """
    if set(decisions) != {"quotes_1e4_cents", "regret_upper"}:
        raise ValueError("Supply only quotes_1e4_cents and regret_upper for a calendar policy")
    quotes = decisions["quotes_1e4_cents"]
    if (type(quotes) is not list or len(quotes) != 16
            or any(type(row) is not list or len(row) != 4 for row in quotes)):
        raise ValueError("Expected 16 rows and 4 sold-count columns")
    # check_input.py has already bound the empirical instance by SHA-256.
    lo, hi = c["price_interval_cents"]
    if ((lo, hi, c["max_rate"], c["inventory"], c["horizon_weeks"]) != (149, 197, 10, 4, 1)
            or F(c["reference_units"], c["reference_weeks"]) != F(336, 113)):
        raise NotImplementedError("The certificate applies only to the registered empirical market")
    unit = 10000
    if any(type(x) is not int or not lo*unit <= x <= hi*unit for row in quotes for x in row):
        raise ValueError("Quotes must be integers in units of 0.0001 cent, within the price interval")
    if any(a < b for row, following in zip(quotes, quotes[1:]) for a, b in zip(row, following)):
        raise NotImplementedError("This revenue certificate requires nonincreasing prices in each column")
    claim = decisions["regret_upper"]
    if type(claim) not in (str, float, int) or len(str(claim)) > 32:
        raise ValueError("Expected a decimal regret guarantee")
    upper = D(str(claim))
    if not upper.is_finite() or not 0 <= upper <= 1 or abs(upper.as_tuple().exponent) > 24:
        raise ValueError("Expected a finite regret guarantee in [0,1] with at most 24 decimal places")

    # The registered empirical calibration uses g = mean / (2*(hi-lo)).
    # Slope magnitudes range from g/2 to 2g, i.e. [7/452, 28/452].
    # The peak revenue floor is lo*mean/2. Price/rate units make both
    # endpoint slopes integral. No observed demand point is forced.
    price_scale = unit * 2**20
    rate_scale = 452 * price_scale
    mass_scale = 10**20
    peak_floor = F(lo * c["reference_units"], 2 * c["reference_weeks"])
    # Coupling to instantaneous feedback can change revenue only if two
    # candidate arrivals share a grid cell. The Poisson rate is at most 10.
    grid_loss = F(4*hi*50, 2**34) / peak_floor
    required = 1 - F(upper) + grid_loss
    schedule = [[(x, x * (price_scale // unit)) for x in row] for row in quotes]

    # A four-state transient Markov chain tracks the sold count. Its
    # generator has infinity norm <= 10, and a stage lasts 1/16 week.
    # Enclose the Taylor remainder for both mass and integrated revenue.
    degree = 15
    z = F(10, 16)
    tail = z**(degree + 1) / math.factorial(degree + 1) / (1 - z/(degree + 2))
    mass_error = math.ceil(mass_scale * tail)
    income_error = math.ceil(mass_scale * tail * F(5*hi*unit, 16))
    scale = 16 * rate_scale
    mass_divisor = math.factorial(degree) * scale**degree
    income_divisor = mass_divisor * (degree + 1) * scale

    def revenue_floor(p, q):
        a, b, c0, d = mass_scale, 0, 0, 0
        revenue = 0
        for row in schedule:
            # Lower all rates at the rectangle's lower corner. The same
            # exponential clocks give later sales and hence no higher prices.
            rates = [max(7*(hi*price_scale-x), q + min(7*(p-x), 28*(p-x))) for _, x in row]
            if not 0 <= min(rates) <= max(rates) <= 5*rate_scale:
                raise ArithmeticError("Rate outside the certified integration range")
            r, s, t, u = rates
            w, x, y, z0 = [rate*quote for rate, (quote, _) in zip(rates, row)]
            h, i, j, k = a, b, c0, d
            income = h*w + i*x + j*y + k*z0
            for n in range(1, degree+1):
                h, i, j, k = -r*h, r*h-s*i, s*i-t*j, t*j-u*k
                m = scale*n
                a, b, c0, d = a*m+h, b*m+i, c0*m+j, d*m+k
                income = income*(m+scale) + h*w + i*x + j*y + k*z0
            revenue += max(0, income//income_divisor - income_error)
            a, b, c0, d = (max(0, v//mass_divisor - mass_error) for v in (a,b,c0,d))
        return revenue

    # Concavity reduces the fluid benchmark to price p and rate q <= 4.
    # At p=lo, q >= peak_floor/lo. Above lo, a small price cut would
    # improve revenue if q < 7*p/452. The capacity case (197,4) is included.
    low = lo * price_scale
    stack = [(low, low, 168*rate_scale//113, 4*rate_scale, False)]
    stack.extend((x*price_scale, (x+16)*price_scale, 7*x*price_scale, 4*rate_scale, True)
                 for x in range(lo, hi, 16))
    cache = {}
    while stack:
        p, p1, q, q1, interior = stack.pop()
        if interior:
            q = max(q, 7*p)
        if q > q1:
            continue
        if (p, q) not in cache:
            if len(cache) >= 16000:
                raise NotImplementedError("Could not certify this guarantee within the subdivision budget")
            cache[p, q] = revenue_floor(p, q)
        if (cache[p, q] * price_scale * rate_scale * required.denominator
                >= mass_scale * unit * p1 * q1 * required.numerator):
            continue
        if p1-p > 1 and (q1-q <= 1 or 12*(p1-p) > q1-q):
            mid = (p+p1)//2
            stack.extend([(p, mid, q, q1, interior), (mid, p1, q, q1, interior)])
        elif q1-q > 1:
            mid = (q+q1)//2
            stack.extend([(p, p1, q, mid, interior), (p, p1, mid, q1, interior)])
        else:
            raise NotImplementedError("Could not certify the claimed regret guarantee")
    return upper


def evaluate(c, s):
    if "quotes_1e4_cents" in s:
        return verify_calendar(c, s)
    # Check the fixed low-price policy and its submitted regret bound.
    lo,hi = c["price_interval_cents"]
    price = s["policy_price_cents"]
    assert type(price) is int and lo <= price <= hi
    if price != lo:
        raise NotImplementedError("A general constant price requires its own regret certificate")
    x = c["inventory"]
    rate = F(c["reference_units"],c["reference_weeks"])
    assert 0 < rate <= c["max_rate"]
    with localcontext() as context:
        context.prec = 60
        mass = (-D(x)).exp()
        loss = D(0)
        for k in range(x):
            loss += (x-k)*mass
            mass *= D(x)/(k+1)
        bound = 1-D(lo)/D(hi)*(1-loss/x)
        assert bound <= D(str(s["regret_upper"])) <= 1 and s["lower"] == 0
        return bound



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'field_case_20261207') != 'field_case_20261207':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    scope = ("Inventory feedback calendar. Certified regret upper endpoint over the full demand class."
             if "quotes_1e4_cents" in decisions else
             "Fixed low-price policy and a Poisson regret upper bound. The value is the bound.")
    return {"passed": True, "category": "verified", "scope": scope, "objective_sense": "min",
            "optimality_checked": False, "value": score,
            "feasibility_passed": True,
            "objective_kind": "policy_upper_bound", "objective_verified": False,
            "verified_objective_interval": [None, str(value)]}

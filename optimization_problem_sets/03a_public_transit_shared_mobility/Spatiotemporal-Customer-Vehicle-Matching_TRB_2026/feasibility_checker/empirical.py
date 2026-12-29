"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F



def _logbeta(a,b):
    return math.lgamma(a)+math.lgamma(b)-math.lgamma(a+b)

def _loginc(x,a,b):
    # log of the unregularized incomplete beta, positive hypergeometric series.
    if x == 1:
        return _logbeta(a,b)
    if x > .5:
        total = _logbeta(a,b)
        return total + math.log1p(-math.exp(_loginc(1-x,b,a)-total))
    term = acc = 1.
    for j in range(1,10000):
        term *= x*(a+b+j-1)/(a+j)
        acc += term
        if term < 1e-17*acc and j>b:
            break
    else:
        raise ArithmeticError('Incomplete beta did not converge')
    return a*math.log(x)+b*math.log1p(-x)+math.log(acc/a)

def _rank30(M,N,V,r):
    p = d = 0.
    for j in range(1,M+1):
        w = sum(((i-1)/N)**(j-1)*(1-(i-1)/N if j<i else 1.) for i in range(j,M+1))/M
        b = N-j+1
        t = _loginc(r*r,j,b)
        p += w*math.exp(t-_logbeta(j,b))
        d += w*math.exp(_loginc(r*r,j+.5,b)-t)
    return p,math.sqrt(V/math.pi)*d

def _trajectory(c,s):
    # Exact constant-state certificates with independent rate segments and shared,
    # possibly changing controls. Both ODEs hold on every interval, also at switches.
    assert c['dimension']==c['norm']==2 and c['tu_minutes']==1
    T=c['horizon_minutes']
    rates=c['rate_profiles']
    assert sum(t['duration'] for t in rates)==T
    assert len(s['intervals'])==len(rates)
    assert set(s)<= {'intervals','objective','certificate'}
    value=0.
    window=c['rate_estimation_window_minutes']
    for seg,t in zip(s['intervals'],rates):
        tau=seg['tau']
        assert set(seg)=={'tau','duration','zones'} and seg['duration']==t['duration']>0
        assert 0<tau<=T and len(seg['zones'])==len(c['zones'])==len(t['demand'])==len(t['supply'])
        for z,u,k,l in zip(c['zones'],seg['zones'],t['demand'],t['supply']):
            assert set(u)=={'id','radius','probability','mean_distance'} and u['id']==z['id']
            M,N,V=z['initial_demand'],z['initial_supply'],z['volume']
            assert 0<M<=N and int(M)==M and int(N)==N and V>0
            assert k>0 and l>0 and tau>=window/k, 'Eq 37, interval below minimum'
            r=u['radius']
            assert 0<r<=1, 'Eq 30 requires defined beta ratios'
            p,d=_rank30(M,N,V,r)
            assert math.isclose(u['probability'],p,rel_tol=1e-10) and math.isclose(u['mean_distance'],d,rel_tol=1e-10)
            flow=M*p/tau
            assert math.isclose(flow,k/window,rel_tol=1e-10) and math.isclose(flow,l/window,rel_tol=1e-10), 'Eq 36, density balance'
            value+=seg['duration']*(flow*d+k/window*tau/2+M*(1-p))/V
    value+=sum(z['initial_demand']+z['initial_supply'] for z in c['zones'])
    if 'objective' in s:
        assert math.isclose(value,s['objective'],rel_tol=1e-10)
    return value

def evaluate(c, s):
    if 'rate_profiles' in c or 'intervals' in s:
        return _trajectory(c,s)
    tau = s["shared_pooling_interval"]
    window = c["rate_estimation_window_minutes"]
    assert 0 < tau <= c["horizon_minutes"], "Invalid pooling interval"
    assert len(s["zones"]) == len(c["zones"]), "Incomplete zonal policy"
    cost = 0
    for z, pol in zip(c["zones"], s["zones"]):
        m, n, V = z["initial_demand"], z["initial_supply"], z["volume"]
        assert pol["id"] == z["id"] and 0 <= pol["radius"] <= 1, "Invalid zone or radius"
        assert tau * z["observed_trip_count"] >= window, "Pooling interval too short"
        if pol["radius"] != 1 or tau * z["observed_trip_count"] != m * window or m != n:
            raise NotImplementedError("A nonstationary policy requires the complete matching state trajectory")
        assert math.isclose(pol["probability"], 1, rel_tol=1e-12)
        # Under full coverage the stationary match rate equals the
        # observed inflow. Evaluate the discrete distance-rank moments.
        expect = F(0)
        for i in range(1, m+1):
            for j in range(1, i+1):
                q = F(i-1,n)
                w = q**(j-1)*(1-q if j < i else 1)/m
                ratio = F(j*math.comb(2*j,j)*4**(n+1), (n+1)*math.comb(2*n+2,n+1)*4**j)
                expect += w*ratio
        distance = math.sqrt(V/math.pi)*float(expect)
        travel = c["horizon_minutes"]*m*distance/(V*tau)
        wait = c["horizon_minutes"]*m/(2*V)
        for name, value in [("travel", travel), ("wait",wait), ("terminal",m+n), ("mean_distance",distance)]:
            if name in pol:
                assert math.isclose(value, pol[name], rel_tol=1e-10), name
        cost += m+n+travel+wait
    if "objective" in s:
        assert math.isclose(cost,s["objective"], rel_tol=1e-10)
    return cost



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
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
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}

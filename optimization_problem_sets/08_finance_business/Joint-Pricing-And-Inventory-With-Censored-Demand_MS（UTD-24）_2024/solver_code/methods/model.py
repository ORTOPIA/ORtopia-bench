from fractions import Fraction as F

def require(ok, message):
    if not ok:
        raise ValueError(message)

def positive(x):
    return max(x, F(0))

def number(x):
    return {"fraction": str(x), "decimal": float(x)}

def interval(lo, hi):
    require(lo <= hi, "reversed interval")
    return {"lower": number(lo), "upper": number(hi)}

def profit17(p,y,theta,b,h):
    g=6*(theta-F(1,2))
    base=4-p/2
    require(-1<g<1 and base>=0 and y>=0,"law or target")
    z=min(F(3),positive(y-base))
    # Integrate the density (1-g)/3 + 2*g*z/9, including its first moment.
    mass=(1-g)*z/3+g*z*z/9
    mom=(1-g)*z*z/6+2*g*z**3/27
    left=(y-base)*mass-mom
    lost=base+3*theta-y+left
    direct=p*(base+3*theta-lost)-b*lost-h*left
    integral=F(0)
    def f(x):
        d=base+x
        return ((1-g)/3+2*g*x/9)*(p*min(d,y)-b*positive(d-y)-h*positive(y-d))
    for lo,hi in [(F(0),z),(z,F(3))]:
        integral+=(hi-lo)/6*(f(lo)+4*f((lo+hi)/2)+f(hi))
    require(direct==integral and min(left,lost)>=0,"continuous density direct vs Simpson")
    return direct

def solve17(a):
    p=F(a["continuous_price_interval"][0])+F(2,3)*(a["continuous_price_interval"][1]-a["continuous_price_interval"][0])
    y=F(4);T=a["periods"]
    require(a["continuous_price_interval"][0]<=p<=a["continuous_price_interval"][1] and y<=a["stock_cap"],"policy menu and price")
    envs=[]
    for theta in a["high_probabilities"]:
        v=T*profit17(p,y,theta,a["lost"],a["holding"])
        base=T*profit17(F(4),F(4),theta,a["lost"],a["holding"])
        hi=T*(4+3*theta)**2/2
        require(base<=v<=hi,"same-law revenue check")
        envs.append(dict(theta=number(theta),profit=number(v),old_policy_profit=number(base),optimum_interval=interval(v,hi),regret_interval=interval(F(0),hi-v)))
    return dict(scope="Original P4 Eq.(1) finite-horizon expected profit with continuous demand and prices; same-law cumulative regret relative to Eq.(2).",
                policy={"price":number(p),"order_up_to":number(y),"rule":"Post the public interval's two-thirds point and top up to four before every demand; empty opening inventory. Nonnegative demand keeps the next inventory between zero and four.",
                        "information":"Price and target are identical under both hidden laws. No latent demand or unmet sales used."},
                environments=envs,proof="Direct polynomial integration and exact piecewise Simpson integration agree. The oracle cannot exceed the maximum unrestricted untruncated revenue after dropping both nonnegative penalties.",
                scope_limit="The specified continuous environments are evaluated separately. No clairvoyant or learning optimality claim.")

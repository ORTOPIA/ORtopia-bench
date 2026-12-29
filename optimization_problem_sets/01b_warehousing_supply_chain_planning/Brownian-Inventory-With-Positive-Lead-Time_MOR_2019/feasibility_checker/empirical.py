"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F


def evaluate(c,s):
    actual = c["selected_days"]
    v=[F(x) for d,x in actual];n=len(v);a=sum(v)/n;var=sum((x-y)**2 for x in v for y in v)/(2*n*n)
    assert var==F(s['sigma_squared'])>0 and -a==F(s['mu'])
    up,down,hold,back=[F(c[k]) for k in ('up_cost','down_cost','holding','backlog')]
    assert min(up,down,hold,back)>0 and c['lead_days']==1 and c['initial_profile']=='X0(u)=a min(u,1)'
    assert len(actual)==46 and min(v)>=0 and len(set(i for i,j in actual))==len(actual)
    H,B=float(hold),float(back)
    g=float(F(c['discount_per_day']));d=float(F(c['impulse_delay_days']));sd=math.sqrt(var);q=s['impulse']
    assert type(q) in (int,float) and 0 <= q < math.inf
    assert d>=0 and 0<float(up)*g*math.exp(g*c['lead_days'])<B and F(s['global_lower_bound_exact'])==up*a/F(c['discount_per_day'])
    # Numerical cross-check in x=sqrt(gamma*t). At x=10, exponential tail below 1e-35.
    cut=math.sqrt(g*(c['lead_days']+d))
    def f(x,q0):
     if x==0:return 0.
     st=sd*x/math.sqrt(g);z=q0/st
     h=H*q0+(H+B)*(st*math.exp(-z*z/2)/math.sqrt(2*math.pi)-q0*.5*math.erfc(z/math.sqrt(2)))
     return 2*x*math.exp(-x*x)*h/g
    def integrate(l,r,q0,n=12000):
     step=(r-l)/n
     return step/3*(f(l,q0)+f(r,q0)+sum((4 if i%2 else 2)*f(l+i*step,q0) for i in range(1,n)))
    cash=float(up)*(float(a)/g+math.exp(-g*d)*q)
    cost=cash+integrate(0,cut,0)+integrate(cut,10,q)
    base=float(up)*float(a)/g+integrate(0,10,0)
    delta=-math.expm1(-g*(c['lead_days']+d))/g
    v0=sd*math.sqrt(2)/g**1.5
    center=cash+H*q/g+(H+B)*v0*math.exp(-q*math.sqrt(2*g)/sd)/4
    assert s['policy_cost_lower']<=center-H*q*delta<=cost<=center+B*q*delta<=s['policy_cost_upper']
    assert abs(base-s['baseline_policy_cost'])<1e-4 and s['global_optimum_proven'] is False

    return cost



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'III-07') != 'III-07':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        if isinstance(decisions, dict) and decisions.get('policy') == 'one_sided_reflection_of_position':
            _verify_policy = _certificate_checker()
            from fractions import Fraction
            from decimal import localcontext
            with localcontext() as context:
                context.prec = 72
                lb, ub, _ = _verify_policy(model, decisions)
            lb, ub = Fraction(lb), Fraction(ub)
            assert lb <= ub
            return dict(passed=True, category="verified", feasibility_passed=True,
                        optimality_checked=False, objective_verified=False,
                        objective_kind="policy_guarantee", objective_sense="min",
                        verified_objective_interval=[str(lb), str(ub)])
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "Constant replenishment plus a delayed impulse. Cost checked by numerical quadrature.",
            "optimality_checked": False, "value": score}


def _certificate_checker():
    """Strict bounds for impulse / singular controls with Brownian input and a one-day order delay."""
    from decimal import Decimal as D,getcontext
    from fractions import Fraction as F
    import math

    class Iv:
        __slots__=('l','r')
        def __init__(self,x,r=None):
            self.l=D(x)
            self.r=self.l if r is None else D(r)
            assert self.l<=self.r
        def __neg__(self):return Iv(-self.r,-self.l)
        def __add__(self,z):
            if not isinstance(z,Iv):z=Iv(z)
            return Iv((self.l+z.l).next_minus(),(self.r+z.r).next_plus())
        __radd__=__add__
        def __sub__(self,z):return self+(-z)
        def __rsub__(self,z):return -self+z
        def __mul__(self,z):
            if not isinstance(z,Iv):z=Iv(z)
            a=(self.l*z.l,self.l*z.r,self.r*z.l,self.r*z.r)
            return Iv(min(a).next_minus(),max(a).next_plus())
        __rmul__=__mul__
        def recip(self):
            assert self.l>0 or self.r<0
            return Iv((1/self.r).next_minus(),(1/self.l).next_plus())
        def __truediv__(self,z):return self*(z if isinstance(z,Iv)else Iv(z)).recip()
        def __rtruediv__(self,z):return self.recip()*z
        def exp(self):return Iv(self.l.exp().next_minus(),self.r.exp().next_plus())
        def __repr__(self):return str((str(self.l),str(self.r)))
        def positive(self):assert self.l>0,self

    def rat(q):
        q=F(q)
        return Iv(q.numerator)/q.denominator
    def sqrt(q):return Iv(q.l.sqrt().next_minus(),q.r.sqrt().next_plus())
    def pi():
        # Exact rational alternating Machin enclosure.
        def at(x):
            lo=sum((-1)**n*F(1,(2*n+1)*x**(2*n+1)) for n in range(30))
            return Iv(rat(lo).l,rat(lo+F(1,61*x**61)).r)
        return 16*at(5)-4*at(239)
    norm=1/sqrt(2*pi())
    def negcdf(z):
        # Φ(-z), z>=0. Taylor integral bracketed by adjacent odd/even partial sums.
        assert 0<=z.l<=z.r<=5
        terms=30 if z.r<2 else 96
        u=-z*z/2
        total=Iv(1)
        term=Iv(1)
        for i in range(1,terms+1):
            term=term*u/i
            if i==terms:prev=total
            total=total+term/(2*i+1)
        prob=Iv('.5')-z*norm*Iv(prev.l,total.r)
        assert 0<prob.l<=prob.r<=D('.5')
        return prob
    def constants(x):
        assert x['lead_days']==1 and x['initial_profile']=='X0(u)=a min(u,1)'
        values=[F(v) for date,v in x['selected_days']]
        a=sum(values)/len(values)
        var=sum((v-a)**2 for v in values)/len(values)
        g,k,j,h,b=map(lambda t:F(x[t]),('discount_per_day','up_cost','down_cost','holding','backlog'))
        assert a>0 and var>0 and g>0 and min(k,j,h,b)>0
        return a,var,g,k,j,h,b
    def generate(x):
        # Floating-point shooting only proposes a subsolution. The proof checks it with directed arithmetic.
        a,var,g,k,j,h,b=map(float,constants(x))
        a0=1468;n=1434;dt=.0001;P=10**12
        def G(z):return (h+g*k*math.exp(g))*z+(h+b)*(math.sqrt(var/(2*math.pi))*math.exp(-z*z/(2*var))-.5*z*math.erfc(z/math.sqrt(2*var)))
        r=G(a0*dt)
        def slope(t,p):return 2/var*(a*p+r-G(t))
        points=[[a0,0]];p=0.
        for i in range(n):
            t=(a0+i)*dt
            A=dt*slope(t,p)
            B=dt*slope(t+dt/2,p+A/2)
            C=dt*slope(t+dt/2,p+B/2)
            D=dt*slope(t+dt,p+C)
            p+=(A+2*B+2*C+D)/6
            points.append([a0+i+1,round(p*P)])
        points.extend([[3250,points[-1][1]],[3600,99*P//100],[4600,0]])
        return dict(policy='one_sided_reflection_of_position',threshold='17/125',down='0',starting_position='0',derivative_nodes=points,axis_scale=10000,slope_scale=P)
    def _verify_policy(x,w):
        assert set(w)=={'policy','threshold','down','starting_position','derivative_nodes','axis_scale','slope_scale'}
        assert w['policy']=='one_sided_reflection_of_position' and w['down']==w['starting_position']=='0'
        a,var,g,k,j,h,b=map(rat,constants(x))
        sd=sqrt(var)
        lead=(-g).exp();eta=k*g*g.exp()
        H=h+eta;B=b-eta;T=h+b
        H.positive();B.positive()
        baseline=k*a/g
        def G(z):
            z0=z/sd
            c=negcdf(z0)
            phi=norm*(-z0*z0/2).exp()
            return H*z+T*(sd*phi-z*c),H-T*c
        # At a downward impulse, its maximum conditional saving is bounded using the
        # entire following unit of lead time. The normal CDF bound grows with r in [0,1].
        K0=j+k*g.exp()-H
        R=Iv('.36')
        extra=Iv(0)
        for i in range(70,200):
            r=rat(F(i,200))
            z=(R+a*(1-r))/sqrt(var*r)
            extra=extra+negcdf(z)
        KR=K0+lead*T*extra/200
        (K0-D('.99')).positive();(KR-D('1.68')).positive()
        # P=V' piecewise affine, V(z)=∫_{-∞}^z P(t)dt.
        assert w['axis_scale']==10000 and w['slope_scale']==10**12
        points=w['derivative_nodes']
        assert points[0]==[1468,0]and points[-1]==[4600,0]
        vals=[]
        for i,(t,p)in enumerate(points):
            assert type(t)==type(p)==int and p>=0
            if i:assert t>points[i-1][0]
            y=D(t)/10000;q=D(p)/D(10**12)
            assert q<= (D('1.68')if y<D('.36')else D('.99'))
            if i and y>D('.36'):assert D(points[i-1][1])/D(10**12)<=D('.99')
            vals.append((y,q))
        assert vals[0][0]>0 and (vals[-1][0]-vals[0][0])*D('1.68')<1
        # Each tangent to convex G is a global lower bound. On a segment the other terms
        # in G−aP+var P'/2 are affine, so it is enough to check both endpoints.
        rho=D('7.382')
        left,dl=G(Iv(vals[0][0]));right,dr=G(Iv(vals[-1][0]))
        assert dl.r<0<dr.l and min(left.l,right.l)>rho
        minimum=D('100')
        for (t,p),(t1,p1)in zip(vals,vals[1:]):
            gv,grad=G(Iv(t))
            dz=t1-t
            slope=Iv(p1-p)/dz
            lhs=gv-a*p+var*slope/2
            rhs=gv+grad*dz-a*p1+var*slope/2
            assert min(lhs.l,rhs.l)>rho,(t,p,p1,lhs,rhs)
            minimum=min(minimum,lhs.l,rhs.l)
        # G + LV - gV >= rho-g since 0<=V<=1. Include the lead discount and
        # drop only the nonnegative first-day nominal running term.
        lower=baseline+lead*(rho-g)/g
        # Primal policy: Y_up(t)=L - inf_{0<=r<=t} W_r, Y_down=0, with W_0=0.
        L=rat(w['threshold'])
        L.positive()
        lam=(a+sqrt(a*a+2*g*var))/var
        z=L/sd
        A=negcdf(z)
        C=negcdf(z+lam*sd)
        density=norm*(-z*z/2).exp()
        excess=sd*density-L*A-(A-(lam*L+lam*lam*var/2).exp()*C)/lam
        excess.positive()
        normal_cost=H*(L+1/lam)+T*excess
        early=T*sd*norm*2/3
        upper=baseline+early+lead*normal_cost/g
        assert upper.r/lower.l<D('1.01')
        return lower.l,upper.r,dict(starts=46,holding_adjusted=str(H.r),shortage_adjusted=str(B.l),down_credit_global=str(K0.l),down_credit_below_036=str(KR.l),dual_rho=str(rho),minimum_segment_tangent=str(minimum),segments=len(points)-1,baseline=str(baseline.l),normal_cost=str(normal_cost.r),discount_hitting_rate=str(lam.r),max_first_day=str(early.r),primal_cost_interval=[str((upper-early*(1-lead)).l),str(upper.r)])
    return _verify_policy

"""Supersolution and stopped promise contracts, original continuous output.
The shutdown objective is conditional on the good hire under the source
comparison max(V_D,V_S). Screening uses the actual type weights."""
from fractions import Fraction as F
import decimal,math
from solve import store

base="""Let A denote high effort, G the effort cost, g the good type and
z=r sigma G/A. Good-type high effort requires promise volatility >= z in
absolute value. Put a=z^2/(2r), P=g sqrt(C), M=P-G,
 Q(w)=A-((w+G)^2+2a)/g^2.
The normalized high-effort HJB residual is nonnegative since multiplying
it by g^2 gives (g sqrt(c)-w-G)^2+(Z^2-z^2)/r. The low effort residual
is >= A-(2G(P+G)+2a)/g^2 > 0. A good participant must have w>=R.
A bad hire's Jensen bound is max_f A f-((R+Gf)/b)^2, 0<=f<=1.
Consequently Q(R) bounds both shutdown and weighted screening.

For a lower policy use output innovation relative to A, multiplied by
Z/sigma in the promise, with feedback drift r(w+G-g sqrt(c)).
At high effort the promise balance holds exactly, and shirking produces
negative drift in discounted cumulative utility plus discounted promise
when Z>z. At a stop give the current promise by paying (w/g)^2 forever
with zero effort. The wealth process is bounded. Every alternative effort
gives bad-type utility <= b/g times good-type utility, because effort costs
are nonnegative. Hence b w_initial/g < R guarantees strict exclusion."""

def generated(d):
    b,g=map(lambda t:F(str(t)),d['theta'])
    A,G,R,r,C,s=(F(str(d[k])) for k in ('effort','effort_cost','reservation','rate','wage_cap','sigma'))
    assert 0<b<g and min(A,G,R,r,C,s)>0 and 0<d['good_share']<1
    z=r*s*G/A
    assert g*g*C<4 and A*g*g>2*G*(2+G)+z*z/r
    def val(w,Z):return A-((w+G)**2+Z**2/r)/g**2
    upper=val(R,z)
    f=max(0,min(1,(A*b*b/(2*G)-R)/G))
    assert A*f-(R+G*f)**2/b**2<upper
    eps=F(1,10**35)
    w=R+eps;Z=z*(1+eps)
    assert 0<w<2*R and (2*R+G)**2<C*g*g and w*b<R*g
    assert 2*r*(R-eps)**2>41**2*Z**2
    series=sum(F(41**j,math.factorial(j)) for j in range(180))
    lower=val(w,Z)-2*A/series
    assert 0<upper-lower<F(1,10**16)
    def print_dec(t,mode):
        with decimal.localcontext() as ctx:
            ctx.prec=42;ctx.rounding=mode
            return str(decimal.Decimal(t.numerator)/decimal.Decimal(t.denominator))
    lo,hi=print_dec(lower,decimal.ROUND_FLOOR),print_dec(upper,decimal.ROUND_CEILING)
    proof=base+"""

For the rational interior policy W starts at R+10^-35, Z=z(1+10^-35),
cash is ((W+G)/g)^2 and the stopping interval is [0,2R]. V=Q with Z
in place of z solves the active linear evaluation equation exactly.
The loss at each endpoint is V(w)+(w/g)^2<=A. The discounted exit
moment is bounded by the sum of the two one-sided hitting transforms,
at most 2 exp(-41) by a squared rational check. The finite positive
Taylor sum through degree 179 bounds exp(41) from below. Both rational
bounds precede outward decimal conversion. No zero-width claim."""
    store('contract_sharp.json',dict(proof=proof.split('\n\n'),lower=lo,upper=hi,
        rational_lower=str(lower),rational_upper=str(upper),rational_width=str(upper-lower),
        active_volatility=str(Z),starting_promise=str(w),ceiling=str(2*R)))
    return dict(lower_bound=lo,upper_bound=hi,global_optimum_proved=False,
        method='rational positive-width promise interval, quadratic HJB and two stopped Brownian exit transforms')

def real(d):
    import numpy as np
    r,s,A,G,R,C,b,g=(d[k] for k in ('r','sigma','aM','g_high','R','cM','theta_b','theta_g'))
    P=g*math.sqrt(C);M=P-G
    z=r*s*G/A
    aa=z*z/(2*r)
    assert R<M and A*g*g>2*G*(P+G)+2*aa
    def Q(w,a):return A-((w+G)**2+2*a)/g**2
    def psi(x,a):
        return math.sqrt(math.pi/(2*a))*math.erf(x/math.sqrt(2*a))
    def phi(x,a):return math.exp(-x*x/(2*a))+x*psi(x,a)
    f=max(0.,min(1.,(A*b*b/(2*G)-R)/G))
    bad=A*f-((R+G*f)/b)**2
    upper=Q(R,aa)
    low=0.
    U=L=None
    # Upper: tighten the unconstrained branch with a small exponential
    # loss and match its first derivative to the saturated-wage ODE.
    for v in np.linspace(.0001,min(M-R-.0001,.22),3000):
        w=M-v
        c=.25*v/math.sqrt(aa)+math.sqrt(1.+(.25*v)**2/aa)+1.e-6
        q=c/math.sqrt(aa)
        Ds=2*v/q
        assert c*c>1.+q*v/2
        h=-(v*v+2*aa+Ds)/g**2*math.exp(v*v/(2*aa))
        j=-2*P/g**2-h*psi(-v,aa)
        terminal=A+j*G+h*phi(G,aa)
        # The low branch is dominated on the left: at its unconstrained
        # wage y=w+G+D'/2 the residual times g^2 equals
        # A g^2 -2G(w+G)-2a - D -G D' - D'^2/4.
        slack=A*g*g-2*G*(w+G)-2*aa-Ds-2*G*v-v*v
        candidate=Q(R,aa)-Ds*math.exp(-q*(w-R))/g**2
        if terminal>1.e-6 and slack>1.e-6 and bad<candidate<upper:
            upper=candidate
            U=dict(v=v,c=c,q=q,h=h,j=j,terminal=terminal,slack=slack)
    # Lower: use the displayed piecewise feedback policy. Evaluate its
    # two linear ODEs with matched value and slope at the switch.
    Z=z*(1+1.e-9);a=Z*Z/(2*r);k=1/math.sqrt(a)
    start=R+1.e-9
    assert b*start<g*R
    for v in np.linspace(0.,min(M-start-.0001,.19),2101):
        w=M-v
        exp=math.exp(-k*w)
        mat=np.array([[exp,1,0,0],[1,exp,v,-phi(-v,a)],
                      [k,-k*exp,-1,-psi(-v,a)],[0,0,G,phi(G,a)]])
        rhs=np.array([-Q(0.,a),A-C-Q(w,a),2*(w+G)/g**2,-A])
        t=np.linalg.solve(mat,rhs)
        correction=np.linalg.norm(np.linalg.inv(mat),np.inf)*np.linalg.norm(mat@t-rhs,np.inf)
        assert correction<2.e-8
        candidate=Q(start,a)+t[0]*math.exp(k*(start-w))+t[1]*math.exp(-k*start)
        if candidate>low:
            low=candidate
            L=dict(switch=w,exp_coefs=t[:2].tolist(),linear=t[2],even=t[3],start=start,volatility=Z)
    assert U and L and 0<low<=upper
    proof=base+"""

For a sharper upper set V=Q-D/g^2 left of s=M-v, D=(2v/q) exp(q(w-s)).
It is concave, decreasing and the optimal utility flow is w+G+D'/2<=P.
The high residual times g^2 is aD''-D-D'^2/4 >=0. The lowest low
residual is at s and is checked there. To the right set
 V=A-C+j x+h phi(x) with x=w-M, phi(x)=exp(-x^2/(2a))+x psi(x),
 psi=sqrt(pi/(2a)) erf(x/sqrt(2a)). These are the affine and even
solutions of V=A-C+x V'+a V''. Match at s with V'=-2P/g^2.
The right branch is concave because phi''=exp(-x^2/(2a))/a and h<0,
so both effort choices now maximize at the wage cap. High minus low is
A+G V'+a V'', with derivative (G-x)V''<=0. Its terminal value is V(P)+C
and is checked positive. This verifies the supersolution everywhere.

The lower uses wages ((w+G)/g)^2 until the switch surface and C above it.
The two pieces of its value are Q with the actual Z plus the two displayed
exponentials, and A-C+j x+h phi(x) on the right. They solve the exact
fixed-control equations. Match value and derivative, freeze at zero or P.
No local time penalty occurs because the first derivative agrees."""
    store('contract_sharp.json',dict(proof=proof.split('\n\n'),active=L,supersolution=U))
    return dict(lower_bound=float(low-5.e-8),upper_bound=float(upper+5.e-8),global_optimum_proved=False,
        method='active cap-matched wage policy and concave free-wage/saturated HJB envelope')

def go(d,tier,src,end):
    return real(d) if tier=='real' else generated(d)


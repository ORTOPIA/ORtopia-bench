"""Empirical P0522. Upper bound for the original nonparametric class.
The policy uses the same stockout convention as the registered low-price
policy. This is a pricing certificate, not a submission to the special
checker that admits only the constant lowest price.

By concavity of rate-indexed revenue, the deterministic benchmark is at
most m*P for some 0<m<=4. Above P the arrival rate is <=m, below P it is
>=m. If m is below the ordinary rate at the maximum price, use P=197:
the comparison remains valid and there is no price above P. Prices are
in cents. Use p_i=149+48*i/N, i=0..N-1, in descending order. T_i is
remaining time at the start of p_i in the no-sale calendar. On the first
sale pause the calendar (hold that price) for h weeks, then resume it.
The inventory cutoff and one-week horizon supersede any pause.

Fix P between p_i and p_(i+1), rounding it up in the denominator.
Write t=1-T_i, u_j=T_i-T_(j-1) for j=1..i, and
B_k(z)=E[min(Poisson(z),k)]. All following revenue quantities are
normalized by 4/m. Their lower bounds are divided by 4*p_(i+1).

No sale before t: couple the rest with homogeneous rate m. Its jth sale
time Y_j dominates the actual sale time. The unpaused calendar location
of that sale is bounded above by max(Y_1,Y_j-h). Each premium of size
48/N thus contributes on at least B_4(m*(u_j+h))-exp(-m*u_j)*B_4(mh)
expected sales, and 149 earns on at least B_4(m*T_i) sales. Call the
normalized bound N(m). It is concave on [0,4]. Indeed for f_s=B_4(ms)/m,
m^3 f_s''=G(ms), G(z)=2B_4(z)-2z B_4'(z)-exp(-z)z^5/6. Then
G'(z)=exp(-z)z^4(z-3)/6 and G(0)=0>G(4)=8-(1336/3)*exp(-4).
(The rational coefficient follows by expanding: 2*(4+12+16+64/6)
+8*(1+4+8+64/6)+1024/6=1336/3.) To see G(4)<0 it suffices that
exp(4)<55, verified below. For premiums m*(u_j+h)<=3, so
f_(u_j+h)''<=f_h''<=0 and (exp(-m*u_j)*f_h)''>=f_h'', as f_h>=0 and
f_h'<=0 by concavity of B_4. Hence check only N(0) and N(4).

A sale before t: the delayed threshold occurs at t+h. Every sale before
it pays at least p_(i+1). If k>=1 units sold before that threshold, a
lower bound on normalized revenue is E_k(m)=(4/m)*[k*p_(i+1)
+149*B_(4-k)(m*(T_i-h)) + sum_j (48/N)*B_(4-k)(m*u_j)].
The rest of the clock has independent increments. E_k decreases in m
and increases in k, since an extra sale early trades away at most its
own price later. Thus use E1=E_1(4), E2=E_2(4), E3=E_3(4).

Write L for the integrated rate along the initial no-sale calendar on
[0,t], and q=1-exp(-L). Exactly one early sale has probability
exp(-L)*integral lambda_s*exp(-h*lambda_s) ds, by conditioning on the
first sale time. Since h*lambda_s<=2, concavity bounds the integral by
L*exp(-h*L/t). Also h/t>=3/2 and L*exp(-L/2)<=1-exp(-L), by sinh.
Consequently, with v=min(3,h/t+1/2) in [2,3], two or more early
sales have probability at least q*(1-(1-q)^v), which is bounded below
by v*q^2-v*(v-1)*q^3/2 by Taylor's theorem. In addition, conditioned on
a first sale at s<t, the remaining hazard over the delayed early window
is L-integral_0^s lambda_u du + h*lambda_s >= L by monotonicity and h>=t.
Hence the probability of three or more early sales is at least
q*(1-(1+L)*exp(-L)) >= q^3/2, using sinh(L)>=L. The t=0 case has q=0.
These bounds apply to lower estimates E1<E2<E3, by replacing the three
conditional payoffs first and then expressing this discrete expectation
as E1*q plus positive increments times the two tail probabilities.
The resulting cubic lower bound is minimized on 0<=q<=2/3 by a certified
supporting tangent. For any x its remainder equals
(q-x)^2*(A-J*(2*x+q)), where A,J are the quadratic and negated cubic
coefficients. A bound on this remainder is checked with exact rationals.
Refinement: integrate the lower tail over first-sale time, rather
than bounding the remaining hazard by L alone. With u the accumulated
hazard up to the first sale, z=1-exp(-u) has unnormalized density 1 on
[0,q]. Monotonicity gives the subsequent early hazard M>=L+(h/t-1)*u.
So 1-exp(-M)>=q+c*z, c=min(1,h/t-1)/3 since q<=2/3. Two subsequent
sales occur with probability >= (1-exp(-M))^2/2, as seen by comparing
derivatives from zero. Integration yields (1+c+c^2/3)*q^3/2 for at
least three early sales. Also, for m=floor(min(32,h/t+1/2))>=3 the
two-sale probability is >=g(q)=q*(1-(1-q)^m). The tangent to g at
x in [0,1/(m+1)] supports g throughout [0,1]. Indeed g' increases on
[0,2/(m+1)], then decreases to 1, and g'(x)<=1. The other cubic term
is convex. We subtract the absolute tangent slope to lower-bound the
result on [0,1]. For smaller exponents use the preceding cubic estimate.
All moments and exponentials are enclosed with directed rounding.
"""
import math
def B(z):return 4-math.exp(-z)*(4+z*(3+z*(1+z/6)))
def C(z):return 3-math.exp(-z)*(3+z*(2+z/2))
def D(z):return 2-math.exp(-z)*(2+z)
def make(N,H,goal):
    inc=48/N;M0=M1=M2=M3=tm=0.;T=[];h=H/1000;pause=B(4*h)
    r0=4*h
    def check(t,i,p):
        z=4*(t-tm);r=z+r0;w=math.exp(-z)
        v=4*i*inc-w*math.exp(-r0)*(M0*(4+r*(3+r*(1+r/6)))+M1*(3+r*(2+r/2))+M2*(2+r)+M3)-pause*w*M0
        v1=3*i*inc-w*(M0*(3+z*(2+z/2))+M1*(2+z)+M2)
        v2=2*i*inc-w*(M0*(2+z)+M1)
        base=149*B(4*t)+v
        e1=p+149*C(4*(t-h))+v1
        e2=2*p+149*D(4*(t-h))+v2
        gain=max(0,base-e1)
        e3=3*p+149*(1-math.exp(-4*(t-h)))+i*inc-w*M0
        G=e2-e1;nu=min(32,.5+h/max(1.e-5,1-t))
        c=min(1.,nu-1.5)/3
        coeff=(1.+c+c*c/3.)*.5*(e3-e2)
        if nu>=3 and gain<=G:
            m=int(nu)
            q=gain/(2*m*G)
            for _ in range(5):
                a=(1-q)**(m-2)
                q-=(G*(1+a*(1-q)*((m+1)*q-1))+3*coeff*q*q-gain)/(G*m*a*(2-(m+1)*q)+6*coeff*q)
            return base+q*(G*(1-(1-q)**m)+coeff*q*q-gain)>=goal*4*p
        nu=min(3,nu)
        J=G*nu*(nu-1)/2-coeff
        q=gain/(2*nu*G)
        for _ in range(3):
            q=q-(2*nu*G*q-3*J*q*q-gain)/(2*nu*G-6*J*q)
        return base-q*(gain-q*(nu*G-J*q))>=goal*4*p
    for i in range(N):
        p=149+(i+1)*inc
        if not check(1.,i,p):return
        a=tm;b=1.
        if i+1<N:
            for _ in range(30):
                c=(a+b)*.5
                if check(c,i,p):b=c
                else:a=c
        z=4*(b-tm);w=math.exp(-z)
        M3=w*(M3+z*(M2+z*(M1/2+z*M0/6)))
        M2=w*(M2+z*(M1+z*M0/2))
        M1=w*(M1+z*M0)
        M0=w*M0+inc
        tm=b;T.append(round(b*10**11))
    return T
def generate(N,H):
    lo=.65;hi=.8;best=None
    for _ in range(21):
        v=(lo+hi)*.5;t=make(N,H,v)
        if t:best=t;lo=v
        else:hi=v
    return lo,best

def verify(T,H):
    """Covered prices are [p_i,p_{i+1}], p_i=149+48*i/N. The seller offers
    the highest grid price p_(N-1) first. The unit-price premiums in the
    proof are indexed by j=1..i. u_j=T_i-T_(j-1) is their duration inside
    suffix i before inserting any pause. Values here are scaled by 4*N.
    """
    from decimal import Decimal as D,localcontext,ROUND_CEILING,ROUND_FLOOR
    from fractions import Fraction as F
    N=len(T);den=10**11
    assert N and T[-1]==den and 0<H<=500
    assert all(type(t) is int for t in T)
    assert all(0<=s<=t for s,t in zip([0]+T,T))
    assert 2*H*den>=3000*(den-T[0]) and H*den<=1000*T[0]
    assert (den-T[0])*1000+H*den<=750*den
    with localcontext() as ctx:
        ctx.prec=48
        ctx.rounding=ROUND_CEILING
        assert ctx.exp(D(4)).next_plus()<55
        def exp_hi(x):return ctx.exp(x.copy_negate()).next_plus()
        def exp_lo(x):return ctx.exp(x.copy_negate()).next_minus()
        def s4(x):return 4+x*(3+x*(1+x/6))
        def s3(x):return 3+x*(2+x/2)
        def s2(x):return 2+x
        h=D(H)/1000
        r=4*h
        h4,h3,h2=s4(r),s3(r),s2(r)
        w0=exp_hi(r)
        with localcontext() as down:
            down.rounding=ROUND_FLOOR
            short=exp_lo(r)*s4(r)
        pause=4-short
        M0=M1=M2=M3=D(0)
        last=0;total=0
        worst=F(0)
        for i,t in enumerate(T):
            # All subtracted moment sums are nonnegative and rounded up.
            z=D(4*(t-last))/den
            w=exp_hi(z)
            M3=w*(M3+z*(M2+z*(M1/2+z*M0/6)))
            M2=w*(M2+z*(M1+z*M0/2))
            M1=w*(M1+z*M0)
            M0=w*M0
            v=D(4*t)/den
            p=149*N+(i+1)*48
            c=149*N+i*48
            loss4=149*N*exp_hi(v)*s4(v)+w0*(M0*h4+M1*h3+M2*h2+M3)+pause*M0
            loss3=149*N*exp_hi(v-r)*s3(v-r)+3*M0+2*M1+M2
            loss2=149*N*exp_hi(v-r)*s2(v-r)+2*M0+M1
            loss1=149*N*exp_hi(v-r)+M0
            n4=4*c-F(loss4)
            n0=F(4*(149*N*t+48*(i*t-total)),den)
            base=min(n4,n0)
            e1=p+3*c-F(loss3)
            e2=2*p+2*c-F(loss2)
            e3=3*p+c-F(loss1)
            assert e3>e2>e1
            assert exp_lo(4-v)*3>D(1)+D('1e-8')
            nu=min(F(32),F(1,2)+F(H*den,1000*(den-t))) if t<den else F(32)
            assert 2<=nu<=32
            gain=max(0,base-e1);G=e2-e1
            c=min(F(1),nu-F(3,2))/3
            coeff=(1+c+c*c/3)*(e3-e2)/2
            if nu>=3 and gain<=G:
                m=int(nu)
                y=float(gain/(2*m*G))
                for _ in range(5):
                    a=(1-y)**(m-2)
                    y-=(float(G)*(1+a*(1-y)*((m+1)*y-1))+3*float(coeff)*y*y-float(gain))/(float(G)*m*a*(2-(m+1)*y)+6*float(coeff)*y)
                x=min(F(1,m+1),F(round(y*10**10),10**10))
                assert 0<=x<=F(1,m+1)
                val=base+x*(G*(1-(1-x)**m)+coeff*x*x-gain)
                slope=G*(1+(1-x)**(m-1)*((m+1)*x-1))+3*coeff*x*x-gain
                value=val-abs(slope)
            else:
                nu=min(nu,F(3))
                A=nu*G
                J=A*(nu-1)/2-coeff
                y=float(gain/(2*A))
                for _ in range(4):
                    y-=(2*float(A)*y-3*float(J)*y*y-float(gain))/(2*float(A)-6*float(J)*y)
                x=F(round(y*10**10),10**10)
                assert 0<=x<=F(2,3) and A>=max(J,0)*(2*x+F(2,3))
                value=base+x*(-gain+x*(A-x*J))-abs(-gain+x*(2*A-3*J*x))
            worst=max(worst,1-value/(4*p))
            M0+=48
            last=t;total+=t
        assert max(T)<=den
        return (worst.numerator*10**11//worst.denominator+1)/10**11

def policy(N=8192,H=430):
    g,ticks=generate(N,H)
    assert len(ticks)==N
    return verify(ticks,H),ticks



def run(n,src,dest,seconds):
    import os,sys,time,json,hashlib
    from pathlib import Path
    assert __debug__
    raw=Path(src).read_bytes()
    c=json.loads(raw)
    assert n=='P0522-real' and c['inventory']==4 and c['horizon_weeks']==1 and c['price_interval_cents']==[149,197]
    start=time.monotonic()
    end=min(start+min(4200.,float(seconds)),float(os.environ.get('OR_UNTIL','inf')))-20
    best=1
    assert hashlib.sha256(raw).hexdigest()=="0c92aed241277520b29d653e42f0343f9c9bf0e661c6d489ca1e6d884205b122"
    H=(500,499,498,497,496)[int(os.getenv("OR_ATTEMPT","0"))%5]
    for N in (768,3072,12288,49152,196608):
        if best<1 and time.monotonic()+.0035*N>end:break
        bound,ticks=policy(N,H)
        print('intervals',N,'h',H,'ub',bound,'first',ticks[0],'elapsed',round(time.monotonic()-start,3),flush=True)
        if bound>=best:continue
        best=bound
        evidence=dict(policy='one pause after first sale',price_grid_intervals=N,
                      suffix_ticks=ticks,duration_denominator=10**11,pause_milliweeks=H,
                      derivation=__doc__)
        res=dict(case_key=n,inputs=[hashlib.sha256(raw).hexdigest(),None],problem_id='P0522',instance_sha256=hashlib.sha256(raw).hexdigest(),sense='min',
                 method='First-sale hazard integration and integer-power Poisson premium certificate',
                 lower_bound=0.,upper_bound=bound,independently_checked=True,evidence=evidence)
        tmp=Path(dest).with_suffix('.part')
        tmp.write_text(json.dumps(res,allow_nan=False))
        tmp.replace(dest)

if __name__=='__main__':
    import sys
    run(*sys.argv[1:])



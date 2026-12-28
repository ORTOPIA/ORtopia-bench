# P0528 continuous global certificate

The domain is Section 2.4, equations (1) through (15), with the supplied vehicle
capacity $K=19$, no schedule coordination, and rates (D1) and (D2). All decimals
are interpreted as decimal rationals. The two arrays are tensor Bernstein
coefficients in $x/L,y/W$. In these inputs the stop cost rate is zero. There are
no candidate lists or required grid values. Partitioning is confined to the
proof of a bound. Both endpoints and internal strip edges are covered.

## Reduction and optimizer

Let $P,D$ be the two directional line demands at $x$, integrated over $y$,
and let $T$ be the sum of the two tail integrals from $y$ to $W$. Write
$S,h,g$ for the line spacing, collection headway and distribution headway.
Set $m=\pi_m/\theta$, $k=m\tau_0$, $M=(\lambda_p+\lambda_d)/(4v_W)$,
$N=\tau_0 T$, $F=(1/h+1/g)/S$. All demand coefficients are strictly positive.
For fixed line controls the stop terms are $MB+(N+kF)/B$, with pointwise
minimum at $B=\sqrt{(N+kF)/M}$ by AM–GM. Integrating density times its tail
gives half the square of line demand. Define

$$
a=(P+D)/(4v_W)+\tau_b H_tD^2/2,\quad b=P/2,\quad c=D/2,\quad
d=(\tau_a+\tau_b)P^2/2,\quad e=\tau_aD^2/2,\quad
r=(\pi_v/\theta+m/v_I)(W+x).
$$

The variable part per unit length is

$$
f=aS+bh+cg+dSh+eSg+rF+\int_0^W2\sqrt{M(N+kF)}\,dy.
$$

The remaining constant is the integral of
$(\lambda_p+\lambda_d)((x+y)/v_I+m(\tau_a+\tau_b))+
(t_{f-t}+H_t/2)\lambda_p+t_{t-f}\lambda_d$ over the rectangle. It is evaluated
exactly by integrating each Bernstein basis function and its first moment.
This derivation keeps the distinct headway in the distribution transfer term
of (4) and uses the area measures in the problem definition.

In log coordinates the original integrand is a sum of convex exponentials,
including the terms that depend on log stop spacing. Pointwise minimization
over log stop spacing preserves convexity by projection of the epigraph.
The terms $aS,bh,cg$ alone give a strictly convex sum. With
$z=r+k\int_0^W\sqrt{M/(N+kF)}\,dy$ the log gradient is

$$
G=(aS+dSh+eSg-zF,\ bh+dSh-z/(Sh),\ cg+eSg-z/(Sg)).
$$

The certificate below proves that the unconstrained stationary point is
strictly feasible at every $x$. Subtracting the last two equations from the
first gives $aS=bh+cg$. Thus $t=\sqrt{(c+eS)/(b+dS)}$, $g=aS/(bt+c)$, $h=tg$,
and $S$ is the unique positive root of $(b+dS)Sh^2=z$. Each positive root
satisfies the full gradient system. The optimum has a continuous representative
by positive definite log Hessian and the implicit function theorem. Integrating
the pointwise minimum bounds every integrable design and the root rule attains
it. Other optimal controls can differ on null sets. The optimizer field defines
this exact rule. The polynomial witness only encloses its cost. Its coefficients
are in ascending local powers, with the right panel used at a shared edge.

## Verified integration

All checks in certify528.py use rational comparisons and outward integer
rounding before the optional conversion of the endpoints to binary numbers.
Each stop integral uses nonnegative Bernstein weights at the indicated nodes.
Rounding the ordinates and then the weighted sum down loses less than two
ticks of size $10^{-32}$. Integer square roots bound both square roots from
each side. The Bernstein tail coefficients for a degree $j$ density are its
suffix sums times $W/(j+1)$ followed by zero.

The following bounds justify analytic remainder estimates. On each normalized
panel $[-1,1]$ complexify one coordinate at a time in the disk $|t|\le4$.
The other coordinate is real. For a Bernstein polynomial with coefficient
vector $p$ of degree $d$, variation on a disk of radius $\rho$ about any
real center in $[0,1]$ is bounded by
$\sum_{j=1}^d {d\choose j}\|\Delta^jp\|_\infty \rho^j$,
by differentiation of the basis and Taylor's formula. The verifier checks
this bound at radius $4/(2n)$ in the normalized physical coordinates for
each axis with $n$ panels. In the $x$ disk each density varies by at most
half its central value. This also bounds its nonnegative line and tail
integrals. Each control varies by at most a tenth of its central value, hence
each reciprocal product varies by at most $(1-0.1)^{-2}-1 < 1/2$ relatively,
by its absolutely convergent geometric series. In the $y$ disk the combined
density varies by at most half its central value and the variation of $N$ is
at most $kF/2$. Thus in either disk the real parts of both $M$ and $N+kF$
are positive and the square roots have analytic branches continued from
the real interval. The integral in $y$ is analytic in the $x$ disk by uniform
boundedness and analyticity.

The explicit guards imply $|P|,|D|\le2250$, $|M|\le375$, $|F|\le500$,
$|r|\le24$, $1/120\le|N+kF|\le105$, $|S|\le0.6$, $|h|,|g|\le0.2$.
For the lower bound, the center has $F\ge2/(0.6\cdot0.2)$ and $k\ge0.001$.
Substitution bounds the two square-root integrands, $f$, and each component
of $G$ by $C=10^6$ in the respective disks. For example $|z|<88$,
$|d|\le50625$, $|e|\le25313$, $|a|<7400$.

All 28 weights are positive, sum to one, and their moments for powers 0 to
55 differ from the uniform probability integral on $[-1,1]$ by at most
$\eta=10^{-30}$, checked with integers. Cauchy's coefficient estimate gives
a uniform remainder $C/(3\cdot4^j)$ after degree $j$. The error of the rule
on a panel mean is at most $E=C(2/(3\cdot4^{55})+2\eta)$, accounting
for both tails and the moment errors. The implementation first encloses the
stop integrals for real $x$ nodes and then integrates the resulting intervals
with the positive outer weights, adding the outer error separately.

## All-point optimality and feasibility

For any component of $G$, let $p$ be its degree-27 Taylor truncation in a
local $x$ panel. Put $T_0=C/(3\cdot4^{27})$ and let $J$ be the maximum
certified absolute gradient component over all integration nodes. The squared
polynomial has degree at most 54 and coefficient absolute sum at most $4C^2$.
Its mean is at most $(J+T_0)^2+4C^2\eta$. The Legendre basis orthonormal
for the uniform probability measure satisfies
$\sum_{l=0}^{27}(2l+1)|P_l(t)|^2\le28^2$ for real $|t|\le1$.
Cauchy–Schwarz therefore bounds every gradient component everywhere by

$$
\epsilon=28\sqrt{(J+T_0)^2+4C^2\eta}+T_0
$$

with upward rounding. Let $A$ be the certified positive lower bound on
$aS,bh,cg$ at the witness. At a log displacement $v$, retaining these
three exponentials and using the tangent of the remaining convex terms gives

$$
f(u+v)-f(u)\ge G\cdot v+
\sum_{j=1}^3 A_j(\exp v_j-1-v_j),\qquad A_j\in\{aS,bh,cg\}.
$$

Here $u$ denotes the log witness. On the boundary of the log cube of
radius $\delta=10^{-6}$ this is at least
$-3\epsilon\delta+A\delta^2/3>0$, since
$\exp v-1-v\ge v^2/3$ for $|v|\le\delta$.
A minimizer on the closed cube is interior and is the unique global log
minimizer. The certificate verifies feasibility of the *whole cube* by
enclosing each control with factors $1-\delta,1+2\delta$ and bounding line
demand on each strip with the real Bernstein variation bound. It checks
the two headway floors, common ceiling and both capacity inequalities.
The analytic stop spacing is positive and finite throughout.

Finally, $|G_j|<A_j$. Minimizing the tangent inequality coordinatewise and
using $\log t\le t-1$ gives the global loss bound
$\sum_j G_j^2/A_j\le3\epsilon^2/A$. Subtract $3L\epsilon^2/A$ from
the lower endpoint of the integrated witness cost. The upper endpoint comes
from the feasible witness. The JSON stores decimal endpoints rounded outward
and the code also verifies enclosure after binary conversion. All bounds
refer to the fixed-capacity continuous problem. No outer optimization over
vehicle types or schedule coordination is assumed.

# Exact average costs for P0519

These certificates cover the registered demand laws on $\{0,1,2\}$ with lead
time one and zero initial stock. Write $a,b,c$ for the three probabilities
and $\mu=b+2c$. The expected charge at after-receipt stock $x$ is
$f(x)=\mathbb E[h(x-D)^++p(D-x)^+]$. An order $q\ge0$ is chosen before
the independent demand $D$ and gives next stock $y=(x-D)^++q$. The
objective is the limsup of the expected average charge over periods
$1,\ldots,T$. Both $x$ and $q$ can be arbitrary nonnegative real numbers.

The two optimization problems have different answers. The order table
attains the minimum over all admissible policies. The scalar target
attains the separate minimum over fixed projected inventory level (PIL)
policies. All arithmetic in the certificate checks is rational.

## All admissible policies

Write $g$ for the claimed optimal cost. Interpolate the supplied bias values
$V(0),\ldots,V(M)$ linearly and extend $V$ constantly to the right of $M$.
The verifier checks
\[
 f(x)+\mathbb E V((x-D)^++q)-V(x)-g\ \ge 0
\]
at all integer pairs $0\le x\le M+2$, $0\le q\le M$. This suffices for
the entire real quadrant. The expression is affine on cells cut out by
integer levels of $x,q,x+q$, whose vertices all have integer coordinates.
Beyond $q=M$ the bias term is constant in $q$. Beyond $x=M+2$ both bias
terms are equal and $f(x)=h(x-\mu)$ is increasing.

For any admissible decision rule, sum the conditional inequalities and
take expectations. The expected average cost is at least
$g+\mathbb E[V(I_1)-V(I_{T+1})]/T$, which tends to $g$ since $V$ is
bounded. At every integer $i$ from $0$ to $M$ the order table satisfies
equality and $i+q\le M$. Starting at zero all subsequent states thus
stay in that set. The endpoint argument now proves attainment of $g$.
The rule orders zero outside the table. The floating-point iteration only
proposes a table. Exact linear equations and the inequality checks certify
its value independently of convergence of that iteration.

## Fixed PIL targets

Set $G(x)=\mathbb E(x-D)^+$. For target $U\ge0$ the order is
$q=(U-G(x))^+$. At $x=0$ we have $G(x)\le U$. If this holds at $x$,
then $y\le x+U-G(x)$, and monotonicity and the Lipschitz constant one
of $G$ imply $G(y)\le U$. Thus $\mathbb E[y\mid x]=U$ at each step.

Use the shift $t=U+\mu-3$ and write
\[
 z=(1-x)^+,\qquad s=(2-x)^+,\qquad \ell=bz+cs .
\]
For each $d$, put $L_d=(d-x)^+$. Then
$y_d=3+t-d+L_d-\ell$. In particular $y_d\ge y_2\ge1+t$.
A prime indicates evaluation at the next stock. Define $Z$ and $R(k)$
as subsequential limits of the averages of $\mathbb E z$ and
$\mathbb E(s-k)^+$ over periods $1,\ldots,T$. Write $m=R(0)$ and
$W=bZ+cm$. All needed shortfalls are bounded for a fixed target and
the finitely many thresholds used at that target. Every subsequence
has a further subsequence on which these averages converge, and shifting
them by one period leaves the limits unchanged. The corresponding cost
limit is
\[
 C=h(U-\mu)+(h+p)W .
\]
The following lower bounds hold on every such subsequence. Attainment
holds on every one at the stated target, establishing the original limsup
claims without any stationarity assumption.

For $0\le t\le1$, after the first receipt $z=0$ and $0\le s\le1-t$.
The possible next values of $s$ are
\[
 s'_0=0,\qquad s'_1=(cs-t)^+,\qquad
 s'_2=1-t-(1-c)s .
\]

### Certificate with zero shift

For arbitrary shifts, discard the nonnegative contribution of demand
zero and bound $s'_1\ge cs-t-(1-b)z$ and
$s'_2\ge1-t-(1-c)s+bz$. This gives
\[
 (1+ac)m\ge c-(b+c)t-abZ,\qquad
 W\ge\frac{c^2-c(b+c)t+bZ}{1+ac}.
\]
At $t=0$ both inequalities are equalities with $Z=0$.

For $t<0$, bound $Z$ using the two successive demands $0,2$, which
occur with probability $ac$. Write $r=1/3$ and
$\rho=c-(1-c)(\mu-1)/r$. The verifier checks $\mu>1$,
$0\le\rho\le1$ and $(1+b+c)r\le1-c$.
When $-r\le t<0$, after the first receipt $z\le-t$ and $s\le1-t$.
Demand zero therefore gives $y_0\ge3-c-(1+b+c)r\ge2$, and the
following demand two gives $z''=-t$. When $t<-r$, demand zero gives
$y_0\ge\mathbb E[y\mid x]=U$, hence $s'\le\mu-1-t$.
Demand two then gives
$z''\ge-t-(1-c)s'\ge\rho(-t)$. Together these imply
$Z\ge ac\rho(-t)$ for negative shifts.
The cost lower bounds on the two sides meet at zero with slopes
\[
 d_+=h-\frac{(h+p)c(b+c)}{1+ac},\qquad
 d_-=d_+-\frac{(h+p)bac\rho}{1+ac}.
\]
The test $d_-\le0\le d_+$ proves optimality at $U=3-\mu$.

### Certificate with a nonzero shift

For any real $t,k$, the following inequality holds.
\[
\begin{split}
 R(k)\ \ge\ &c(1-t-k)-c(1-c)m-b(1-b)Z\\
             &+bcR((k+t)/c)+c(1-c)R((1-t-k)/(1-c)).
\end{split}
\]
Discard the demand-zero term. For demand one use
$(s'_1-k)^+\ge(cs-t-k)^+-(1-b)z$. For demand two use
$(s'_2-k)^+\ge(1-t-(1-c)s-k)^+$ and expand the latter by
$v^+=v+(-v)^+$. For $0\le t\le1$ and $k\ge0$ the displayed inequality
is an equality by the three transition formulas above.

Start at $k=0$. Each symbol of the certificate word selects the first
or second transformed threshold and drops the other nonnegative term.
After any number of steps the bound has the form
\[
 m\ge A+Bt-D_0m-EZ+wR(u+vt).
\]
The support array stores $(A,B,D_0,E,w,u,v)$. Initially only $w=1$ is
nonzero. Before each selection add
$w(c(1-u),-c(1+v),c(1-c),b(1-b))$ to $(A,B,D_0,E)$, then replace
$(u,v,w)$ by
\[
 (u/c,(v+1)/c,wbc) \quad\text{or}\quad
 ((1-u)/(1-c),(-1-v)/(1-c),wc(1-c)).
\]
The verifier computes $\hat t=(1-u)/(1+v)$ at the end and checks that
it is in $(0,1)$. At that shift all input thresholds must lie in
$[0,1-\hat t]$ and every dropped threshold must be at least $1-\hat t$.
The final threshold equals $1-\hat t$ too. Thus all dropped terms and
the final term vanish there and the bound is attained with $Z=0$.

The test $b(1+D_0)\ge cE$ gives the global inequality
\[
 W\ge\frac{c(A+Bt+wR(u+vt))}{1+D_0}.
\]
Dropping the last term gives a lower affine support for the cost
with slope $d_-=h+(h+p)cB/(1+D_0)$. On the right, for
$\hat t\le t\le1$, the disjoint demand suffixes $02$, $012$ and
$0112$ each force $s=1-t$ after the initial transient. Their combined
probability is $\alpha=ac(1+b+b^2)$. Hence $R(k)\ge\alpha(1-t-k)$.
For $t>1$ the same bound follows from $s\ge0$. This gives a second
support with slope
\[
 d_+=d_--\frac{(h+p)cw\alpha(1+v)}{1+D_0}.
\]
Both meet the achieved cost at $\hat t$, where $1-\hat t-u-v\hat t=0$.
Checking $d_-\le0\le d_+$ proves global optimality at $U=3-\mu+\hat t$.
The search over words only locates certificates. The two affine
bounds cover all real targets, including arbitrarily large ones.

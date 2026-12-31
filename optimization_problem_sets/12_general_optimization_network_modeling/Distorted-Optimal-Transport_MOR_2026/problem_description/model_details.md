# Distorted optimal transport model

## Setting

The quantile function of each quantity specifies its individual distribution. These distributions alone rarely determine the probability of a costly pair. For example, matching high ranks to high ranks or high ranks to low ranks can change the distribution of the sum even when both marginal laws remain uniform. The decision maker chooses a joint distribution in advance to minimize a distorted expectation of cost.

## General model

- **Data** include marginal probability measures $\mu,\nu$ on the real line, a Borel cost $c$ bounded on the product of their supports, and a nondecreasing function $h:[0,1]\to[0,1]$ with $h(0)=0$ and $h(1)=1$.
- **The decision** is a joint Borel probability measure $\pi$. For all Borel sets $A,B$ on the line, $\pi(A\times\mathbb R)=\mu(A)$ and $\pi(\mathbb R\times B)=\nu(B)$. Write $\Pi(\mu,\nu)$ for the set of all such measures.
- **The objective** depends on the cost survival function $S_\pi(z)=\pi\{(x,y):c(x,y)>z\}$. Compute the strict exceedance probability first, then distort that probability. This definition also covers atoms in the cost distribution.

$$
\min_{\pi\in\Pi(\mu,\nu)}\mathcal E_\pi^h[c(X,Y)]
=\min_{\pi\in\Pi(\mu,\nu)}
\left(\int_0^\infty h(S_\pi(z))\,dz
+\int_{-\infty}^0[h(S_\pi(z))-1]\,dz\right).
$$

## Reading the instance data

The quantile level $u$ and exceedance probability $t$ range over $[0,1]$. Each quantile function sends a standard uniform variable to its prescribed marginal. The two ranks may have any dependence. Each $M$ bounds cost for every feasible coupling, and in these instances the objective reduces exactly to the integral from zero to $M$.

### Small

Use the two standard uniform marginals and the distortion of Example 2.

$$
Q_X(u)=Q_Y(u)=u,\quad c(x,y)=x+y,\quad M=2.
$$

$$
h(t)=\begin{cases}
2t-2t^2,&0\le t\le 1/2,\\
1-2t+2t^2,&1/2<t\le1.
\end{cases}
$$

### Medium

The marginal supports are $[1,3]$ and $[0,3]$. The distortion is convex.

$$
Q_X(u)=1+u+u^2,\qquad Q_Y(u)=2u+u^3.
$$

$$
c(x,y)=x+y,\qquad h(t)=t^2,\qquad M=6.
$$

### Large

The marginal supports are $[8,432]$ and $[1/27,2]$. Write $s_+=\max\{s,0\}$. The cost is the product of the positive parts and the distortion is concave.

$$
Q_X(u)=(1+u)^4(2+u)^3,\qquad Q_Y(u)=\frac{(1+u)^4}{(3-u)^3}.
$$

$$
c(x,y)=x_+ y_+,\qquad
h(t)=1-\frac{(1-t)^2+2(1-t)^5+(1-t)^9}{4},\qquad M=864.
$$

## Source and scope

The general model follows equations (2) and (9) in [Distorted Optimal Transport](https://doi.org/10.1287/moor.2024.0591) by Liu, Wang, Wang and Zhuang. The small case uses the data of Example 2 in (9). That example compares two particular couplings and makes no global minimum claim for those values. The benchmark supplies the medium and large inputs under the same formulation.

All three tiers allow every coupling of the prescribed marginals, including singular couplings. No grid, assignment matrix, list of copulas or midpoint equality is required. The combination of marginal laws, cost and distortion distinguishes the tiers.

# Distorted optimal transport

## Decision and constraints

Given two marginal laws $\mu,\nu$ on the real line, a cost $c$ and a probability distortion $h$, choose a joint law $\pi$ before observing either outcome. Each instance supplies quantile functions $Q_X,Q_Y$. For $U$ uniform on $[0,1]$, $Q_X(U)$ has law $\mu$ and $Q_Y(U)$ has law $\nu$. These statements specify only the two marginals.

Let $\mathcal P(\mathbb R^2)$ denote all Borel probability measures on the plane and $\mathcal B(\mathbb R)$ the Borel sets on the line. Require $\pi\in\mathcal P(\mathbb R^2)$ and

$$
\begin{aligned}
\pi(A\times\mathbb R)&=\mu(A) &&\forall A\in\mathcal B(\mathbb R),\\
\pi(\mathbb R\times B)&=\nu(B) &&\forall B\in\mathcal B(\mathbb R).
\end{aligned}
$$

Write $\Pi(\mu,\nu)$ for all such laws. Singular couplings are admissible. Independence, a joint density and a deterministic transport map are all optional.

## Objective

Let $S_\pi(z)=\pi\{(x,y):c(x,y)>z\}$. The distortion $h:[0,1]\to[0,1]$ is nondecreasing with $h(0)=0,\ h(1)=1$. Solve

$$
\min_{\pi\in\Pi(\mu,\nu)}
\left[
\int_0^\infty h(S_\pi(z))\,dz+
\int_{-\infty}^0\big(h(S_\pi(z))-1\big)\,dz
\right].
$$

In each tier, $0\le c(X,Y)\le M$ almost surely, so the objective equals $\int_0^M h(S_\pi(z))\,dz$. Specify the feasible joint law, its value and an optimality argument or verified lower and feasible upper bounds.

## Instance data

Solve each tier separately with $u,t\in[0,1]$. The medium and large cases are benchmark constructions under equation (9).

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

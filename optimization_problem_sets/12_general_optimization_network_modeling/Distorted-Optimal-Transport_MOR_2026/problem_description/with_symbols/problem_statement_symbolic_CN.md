# 扭曲最优运输

## 决策与约束

给定两个实值随机量的边缘分布 $\mu,\nu$、成本函数 $c$ 和概率扭曲函数 $h$。在观测到两个随机量之前，选择一个联合分布 $\pi$，使成本的扭曲期望最小。每档给出分位函数 $Q_X,Q_Y$。若 $U$ 在 $[0,1]$ 上均匀分布，则 $Q_X(U)$ 的分布为 $\mu$，$Q_Y(U)$ 的分布为 $\nu$。这两条定义只规定各自的边缘分布。

记 $\mathcal P(\mathbb R^2)$ 为平面上的全体博雷尔概率测度，$\mathcal B(\mathbb R)$ 为实直线上的博雷尔集族。要求 $\pi\in\mathcal P(\mathbb R^2)$ 且

$$
\begin{aligned}
\pi(A\times\mathbb R)&=\mu(A) &&\forall A\in\mathcal B(\mathbb R),\\
\pi(\mathbb R\times B)&=\nu(B) &&\forall B\in\mathcal B(\mathbb R).
\end{aligned}
$$

满足这些条件的所有联合分布组成 $\Pi(\mu,\nu)$。允许奇异分布，无须具有联合密度、满足独立性或由确定性映射生成。

## 目标

令 $S_\pi(z)=\pi\{(x,y):c(x,y)>z\}$。函数 $h:[0,1]\to[0,1]$ 非减，且 $h(0)=0,\ h(1)=1$。目标为

$$
\min_{\pi\in\Pi(\mu,\nu)}
\left[
\int_0^\infty h(S_\pi(z))\,dz+
\int_{-\infty}^0\big(h(S_\pi(z))-1\big)\,dz
\right].
$$

三档的成本都满足 $0\le c(X,Y)\le M$ 几乎处处成立。因此目标可等价写为 $\int_0^M h(S_\pi(z))\,dz$。请给出可行联合分布的完整描述、目标值和最优性依据，或可验证的下界与可行上界。

## 实例数据

每档单独求解，$u,t\in[0,1]$。中、大档是依据论文式（9）构造的测评数据。

### 小档

采用原论文例 2 的数据。两个边缘分布均为标准均匀分布。

$$
Q_X(u)=Q_Y(u)=u,\quad c(x,y)=x+y,\quad M=2.
$$

$$
h(t)=\begin{cases}
2t-2t^2,&0\le t\le 1/2,\\
1-2t+2t^2,&1/2<t\le1.
\end{cases}
$$

### 中档

两个边缘分布的支撑集分别为 $[1,3]$ 和 $[0,3]$，扭曲函数为凸函数。

$$
Q_X(u)=1+u+u^2,\qquad Q_Y(u)=2u+u^3.
$$

$$
c(x,y)=x+y,\qquad h(t)=t^2,\qquad M=6.
$$

### 大档

两个边缘分布的支撑集分别为 $[8,432]$ 和 $[1/27,2]$。记 $s_+=\max\{s,0\}$，成本为两数正部的乘积，扭曲函数为凹函数。

$$
Q_X(u)=(1+u)^4(2+u)^3,\qquad Q_Y(u)=\frac{(1+u)^4}{(3-u)^3}.
$$

$$
c(x,y)=x_+ y_+,\qquad
h(t)=1-\frac{(1-t)^2+2(1-t)^5+(1-t)^9}{4},\qquad M=864.
$$

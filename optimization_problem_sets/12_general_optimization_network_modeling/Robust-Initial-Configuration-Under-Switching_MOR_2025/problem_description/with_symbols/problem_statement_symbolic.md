# Robust-to-Dynamics Optimization

A system operator chooses the initial state of a discrete-time system that must stay within a prescribed safe region. Before choosing, the operator knows the initial-state cost coefficients, the safe region, and the matrices that determine the allowable updates. The operator chooses $x=x_0$ once, before any switching occurs. This is the sole decision, with $n$ continuous coordinates that can take any real values before the safety constraints are imposed. Later states are determined by $x$ and the sequence of update matrices. The operator seeks to minimize the linear initial-state cost $c^T x$ while keeping the system safe at time zero and at every later time along every admissible trajectory.

## Input data

The state dimension $n$ and the number $s$ of supplied dynamics matrices are positive integers. The number $m$ of safety rows is a nonnegative integer. The fixed data are $A\in\mathbb R^{m\times n}$, $b\in\mathbb R^m$, $c\in\mathbb R^n$, and $G_1,\ldots,G_s\in\mathbb R^{n\times n}$. Their entries can be arbitrary real numbers. The dynamics matrices are supplied in index order and may repeat. The safe region $P$ consists of the states $x\in\mathbb R^n$ that satisfy $Ax\le b$ componentwise. Each row of $A$ gives a linear expression in the state coordinates, and the corresponding entry of $b$ gives its upper bound. When $m=0$, $P$ is the entire state space. The model allows $P$ to be unbounded and allows the origin to lie outside its interior. The dynamics matrices may have any joint spectral radius.

## Admissible trajectories

At each step $k=0,1,2,\ldots$, any matrix $M$ in $\operatorname{conv}\{G_1,\ldots,G_s\}$ may act on the current state $x_k$ to produce $x_{k+1}=Mx_k$. Every step admits the full convex hull regardless of earlier choices. To form $M$, choose real weights $\lambda_i\ge 0$ for $i=1,\ldots,s$ with $\sum_{i=1}^s\lambda_i=1$. Zero weights are allowed. The matrix $M=\sum_{i=1}^s\lambda_iG_i$ lies in $\mathbb R^{n\times n}$. For every row $p$ and column $q$ from one through $n$, its entry is $M_{pq}=\sum_{i=1}^s\lambda_i(G_i)_{pq}$. The hull consists of all matrices constructed from these admissible weights.

## Exact safety constraints

For every integer $k\ge 0$ and every allowed sequence $M_0,\ldots,M_{k-1}$, the state reached from $x_0=x$ must satisfy $Ax_k\le b$ componentwise. In particular, $Ax\le b$ at the initial time.

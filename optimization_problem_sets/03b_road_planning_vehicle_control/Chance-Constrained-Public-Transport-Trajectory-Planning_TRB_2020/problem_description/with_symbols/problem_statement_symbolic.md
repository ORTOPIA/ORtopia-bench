# Bus speed planning at signalized intersections

A bus measures speed and position $X_0=(v_0,x_0)^\top$ at time $t_0=k\Delta t$ and plans its desired speeds up to the next stop.

With $\Delta t=2$ seconds, $N=\max\{5,(t_{\rm ETA}-t_0)/\Delta t\}$ must be integral. For $i=1,\ldots,N$, the timetable gives position $r_i$ at $t_i=t_0+i\Delta t$. Desired speed $u_i\in\mathbb R$ is specified at the step start. Only the first command is applied. With response time $1.25\le\tau\le2.5$ seconds, state and tracking error satisfy

$$v_i=v_{i-1}+\frac{\Delta t}{\tau}(u_i-v_{i-1}),\quad x_i=x_{i-1}+\Delta t\, v_{i-1},\quad z_i=r_i-x_i.$$

Only the first command is bounded by $0\le u_1\le\min(v_{\rm btl}(k),v_{\rm lim})$. Require $|z_N|<\varepsilon$ and $v_N=0$ for $\varepsilon>0$. Signals have fixed timing. Each signal supplies retained open jam and discharge intervals at each step’s probability level, or the vehicle-count selection and aggregation rules defining them. For every signal, step and retained interval, $x_i\in\hat R_J$ requires $v_i=0$ and $x_i\in\hat R_C$ requires the signal’s critical discharge speed $v_i=v_C$. All overlapping conditions apply.

Inflows are independent, traffic enters in free flow, queues do not spill back and the bus has negligible effect on the triangular flow-density relation. Each signal has stop line $L$, cycle $T>0$ and red offsets $t_1^r,t_2^r$. Relative to its time origin, $c=\lfloor t/T\rfloor$, $A_c=t_1^r+cT$, $B_c=t_2^r+cT$. Each constant-flow scenario has count $n_a$ and probability $p_a>0$ with $\sum_a p_a=1$. Let $q=n_a/T$, $0<q<Q_C=v_f\rho_C$, $v_f>0$, $0<\rho_C<\rho_J$ and $\rho_A=q/v_f$. Queue, discharge, departure and pressure speeds are

$$W_1=-q/(\rho_J-\rho_A),\qquad W_2=W_4=-Q_C/(\rho_J-\rho_C),\qquad W_3=(Q_C-q)/(\rho_C-\rho_A).$$

For each signal and scenario, a cycle $c_0$ preceding all sample cycles has given residual point $(b,h)$ with $b\le A_{c_0}$ and $h\le L$. In each subsequent cycle the intersection $(s,g)$ and new residual point $(b',h')$ satisfy the following relations with nonzero denominators.

$$s=\frac{-W_1 b+W_2 B_c+h-L}{W_2-W_1},\quad g=h+W_1(s-b),\quad b'=\min\left(A_c,\frac{-W_3s+W_4A_c+g-L}{W_4-W_3}\right),\quad h'=\min(L,g+W_3(b'-s)).$$

At $t=t_i$, write $D=L+W_2(t-B_c)$, $P=L+W_4(t-A_c)$, $P^\prime=L+W_4(t-A_c-T)$, $S=g+W_3(t-s)$ and $E=h+W_1(t-b)$. The respective jam and discharge intervals are

$$R_J=(\max(D,P^\prime),\min(L,S)),\qquad R_C=(\max(P,E),\min(L,D)).$$

Let $z(u)$ denote the tracking error vector and $Q,R$ be given positive definite diagonal matrices. Choose the command sequence to minimize

$$\tfrac12\big[z(u)^\top Qz(u)+u^\top Ru-z(0)^\top Qz(0)\big].$$

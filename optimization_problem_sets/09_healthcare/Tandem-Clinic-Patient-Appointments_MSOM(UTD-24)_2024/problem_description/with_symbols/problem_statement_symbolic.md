# Appointment Scheduling in a Tandem Clinic

A hospital sets continuous appointments $a_k^n$ for $K$ patients visiting $N$ single-provider stations. All patients are punctual and visit every station in sequence. The patient order is fixed and identical at each station. Service is uninterrupted. The nonempty finite set $\Omega$ gives equally likely scenarios with service durations $d_{kn}^\omega\ge0$. One schedule applies to all scenarios. Station $n$ has regular closing time $T_n\ge0$.

The first patient starts the schedule at time zero. Appointments are nondecreasing along both orders and cannot exceed regular closing. Service starts immediately when both patient and provider are ready. Each provider leaves once regular hours have ended and the last patient has finished. The following rules uniquely determine the times in each scenario.

Rates are nonnegative. Regular and leisure waiting rates are patient-specific. Regular idle, recoverable idle and overtime rates are station-specific. Leisure waiting and recoverable idle time cost at most their regular counterparts. Choose the appointments to minimize the scenario average of the five costs.

$$
\begin{gathered}
a_1^1=0,\qquad 0\le a_k^n\le T_n,\qquad
a_k^n\le a_{k+1}^n,\qquad a_k^n\le a_k^{n+1}.
\end{gathered}
$$

Order constraints apply only where successors exist. Suppress scenario superscripts below. $R,A,S,C,F$ denote readiness, provider availability, service start, completion and actual closing.
$$
\begin{aligned}
P_{kn}&=\begin{cases}a_k^n& n=1,\\ C_{k,n-1}& n>1,\end{cases}
& V_{kn}&=\begin{cases}a_k^n& k=1,\\ C_{k-1,n}& k>1,\end{cases}\\
R_{kn}&=\max(a_k^n,P_{kn}), & A_{kn}&=\max(a_k^n,V_{kn}),\\
S_{kn}&=\max(R_{kn},A_{kn}), & C_{kn}&=S_{kn}+d_{kn}^\omega,\\
F_n&=\max(T_n,C_{Kn}). &&
\end{aligned}
$$

The five rates satisfy $0\le\ell_k\le w_k$, $0\le u_n\le i_n$ and $o_n\ge0$.
$$
\begin{aligned}
J_\omega={}&\sum_{k,n}\big[w_k(S_{kn}-R_{kn})+\ell_k(R_{kn}-P_{kn})\big]\\
&+\sum_{k,n}\big[i_n(S_{kn}-A_{kn})+u_n(A_{kn}-V_{kn})\big]\\
&+\sum_n o_n(F_n-T_n),\\
&\min_{a}\ \frac{1}{|\Omega|}\sum_{\omega\in\Omega}J_\omega .
\end{aligned}
$$

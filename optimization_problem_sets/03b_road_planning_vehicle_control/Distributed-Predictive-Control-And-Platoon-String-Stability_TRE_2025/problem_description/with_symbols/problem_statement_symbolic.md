# Local predictive-control problem $\mathscr P_i(t)$

**Data and roles.** The followers are $i\in\{1,\ldots,N\}$ and the virtual leader is node $0$. An edge $j\to i$ carries data to $i$. The augmented graph is a DAG containing a directed spanning tree rooted at $0$. Let $I=\mathbb I_i$ be the nonempty sender set, $m=|I|$, and $f\in I$ the designated nearest sender. Write $H=N_p$, $d=\Delta t$, $C=(1,0)$, $D=(0,1)$, $A_d=\left(\begin{smallmatrix}1&d\\0&1\end{smallmatrix}\right)$ and $B_d=(0,d)^\mathsf T$.

At fixed $t$, abbreviate the predicted $\bar x_i^p(k\mid t),\bar u_i^p(k\mid t),\bar e_i^p(k\mid t),s_i^p(k\mid t),S_i^p(k\mid t)$ by $x_k,u_k,e_k,s_k,S_k$. Superscript $a$ denotes a fixed assumed trajectory in the current window, and a star denotes the solution. Supply $\bar x_i(t)$, the history $\bar e_i(0\mid\tau)$ for $0\leq\tau<t$, own assumed states $x^a_{i,k}$, received states $x^a_{j,k}$ and the assumed slide $s^a_{f,k}$. The leader has $s^a_{0,k}=0$. The constants $l,h_i$ specify distance and headway, $k_i>0$, $0<\beta<1$, $Q_i,R_i>0$ are scalar weights and $F_i$ is positive definite on the two-component state.

Choose $u_0,\ldots,u_{H-1}\in\mathbb R$ to minimize

$$J_i=\sum_{k=0}^{H-1}\left(\sqrt{Q_i}|S_k|+\sqrt{R_i}|u_k|+\sqrt{(x_k-x^a_{i,k})^\mathsf T F_i(x_k-x^a_{i,k})}\right).$$

Define the spacing function $E_i(x,\{y_j\})=m^{-1}\sum_{j\in I}[Cx-Cy_j+(i-j)(l+h_iDx)]$. With $K=k_{xi}$, impose

$$x_0=\bar x_i(t),\qquad x_{k+1}=A_dx_k+B_du_k,\qquad u_k\in(\mathbb U_i\ominus K\mathbb Z_{xi})\ominus k_{di}\mathbb W_i\quad(0\leq k<H).$$

$$\begin{aligned}e_k&=E_i(x_k,\{x^a_{j,k}\}),\\s_k&=e_k+k_i d\left(\sum_{\tau=0}^{t-1}\bar e_i(0\mid\tau)+\sum_{r=0}^k e_r\right),\\S_k&=\beta^{i-f}s^a_{f,k}-s_k,\qquad x_k\in\mathbb X_i\ominus\mathbb Z_{xi}\quad(0\leq k\leq H),\\S_H&=0.\end{aligned}$$

Both identifier differences are signed. Define $A\ominus B=\{z:z+B\subseteq A\}$. The admissible state and input sets are $\mathbb X_i,\mathbb U_i$, $K$ stabilizes deviations, $\mathbb Z_{xi}$ is a robust positively invariant deviation tube and $k_{di}$ is the disturbance coefficient.

**Physical control and message update.** The plant obeys $\dot p_i=v_i$, $\dot v_i=u_i+d_i$, $d_i\in\mathbb W_i$. Its nominal counterpart omits $d_i$. Initially, propagate the assumed trajectory at zero acceleration from the actual state. Followers send assumed states and slides to their out-neighbors. When a follower's initial slide is needed as a message it must be supplied. At the old assumed endpoint set $e^a_H=E_i(x^a_{i,H},\{x^a_{j,H}\})$ and compute

$$u_v=\frac{\sum_{j\in I}(Dx^a_{j,H}-Dx^a_{i,H})-m k_i e^a_H}{h_i\sum_{j\in I}(i-j)}.$$

For a nonzero denominator, extend the assumed trajectory using $u_v$. With $+$ denoting the next update, set $x^{a,+}_{i,k}=x^*_{k+1}$ and $s^{a,+}_{i,k}=s^*_{k+1}$ for $k<H$. Set $u^{a,+}_{i,k}=u^*_{k+1}$ for $k<H-1$, $u^{a,+}_{i,H-1}=u_v$, $s^{a,+}_{i,H}=0$ and $x^{a,+}_{i,H}=A_dx^a_{i,H}+B_du_v$. Advance $\bar x_i(t+1)=A_d\bar x_i(t)+B_du^*_0$ and apply $u_{\rm act}=u^*_0+K(x_i(t)-\bar x_i(t))$.

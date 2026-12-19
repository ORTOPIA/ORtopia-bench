# Local predictive-control problem $\mathscr P_i(t)$

**Data and roles.** The followers are $i\in\{1,\ldots,N\}$ and the virtual leader is node $0$. An edge $j\to i$ carries data to $i$. The augmented graph is a DAG containing a directed spanning tree rooted at $0$. The accompanying printed clause describes $n_0=0,\ldots,n_N=i$ through all nodes and reuses $i$ as a running index. Such a path is a stronger requirement than root reachability. Let $I=\mathbb I_i$ be the nonempty sender set, $m=|I|$, and $f\in I$ the designated nearest sender. The source supplies no general metric, tie rule or ordering of identifiers along edges. Write $H=N_p$, $d=\Delta t$, $C=(1,0)$, $D=(0,1)$, $A_d=\left(\begin{smallmatrix}1&d\\0&1\end{smallmatrix}\right)$ and $B_d=(0,d)^\mathsf T$. The paper defines its inclusive integer ranges for strictly ordered endpoints. The test horizons allow all the shortened shift ranges.

At fixed $t$, abbreviate the predicted $\bar x_i^p(k\mid t),\bar u_i^p(k\mid t),\bar e_i^p(k\mid t),s_i^p(k\mid t),S_i^p(k\mid t)$ by $x_k,u_k,e_k,s_k,S_k$. Superscript $a$ denotes a fixed assumed trajectory in the current window, and a star denotes the solution in the paper's update rule. Supply $\bar x_i(t)$, the history $\bar e_i(0\mid\tau)$ for $0\leq\tau<t$, own assumed states $x^a_{i,k}$, received states $x^a_{j,k}$ and the assumed slide $s^a_{f,k}$. The leader has $s^a_{0,k}=0$. The history retains its printed lack of a trajectory superscript. The constants $l,h_i$ specify distance and headway, $k_i>0$, $0<\beta<1$, $Q_i,R_i>0$ are scalar weights and $F_i$ is positive definite on the two-component state.

**Objective (14a), (15).** Choose $u_0,\ldots,u_{H-1}\in\mathbb R$ to minimize

$$J_i=\sum_{k=0}^{H-1}\left(\sqrt{Q_i}|S_k|+\sqrt{R_i}|u_k|+\sqrt{(x_k-x^a_{i,k})^\mathsf T F_i(x_k-x^a_{i,k})}\right).$$

Each term is a norm. The sum ends at $H-1$ and charges only follower $i$.

**Constraints (14b)–(14i).** Define the spacing function $E_i(x,\{y_j\})=m^{-1}\sum_{j\in I}[Cx-Cy_j+(i-j)(l+h_iDx)]$. With $K=k_{xi}$, impose

$$x_0=\bar x_i(t),\qquad x_{k+1}=A_dx_k+B_du_k,\qquad u_k\in(\mathbb U_i\ominus K\mathbb Z_{xi})\ominus k_{di}\mathbb W_i\quad(0\leq k<H).$$

$$\begin{aligned}e_k&=E_i(x_k,\{x^a_{j,k}\}),\\s_k&=e_k+k_i d\left(\sum_{\tau=0}^{t-1}\bar e_i(0\mid\tau)+\sum_{r=0}^k e_r\right),\\S_k&=\beta^{i-f}s^a_{f,k}-s_k,\qquad x_k\in\mathbb X_i\ominus\mathbb Z_{xi}\quad(0\leq k\leq H),\\S_H&=0.\end{aligned}$$

Both identifier differences are signed. The history sum is empty initially, and the prediction sum includes $e_0$ and $e_k$. The terminal condition is $s_H=\beta^{i-f}s^a_{f,H}$. A general endpoint can have nonzero $s_H$ or $e_H$. For sets, $A\ominus B=\{z:z+B\subseteq A\}$. The actual state and input sets remain abstract and their erosions can be empty. The source gives the design duties of a stabilizing gain $K$ and a robustly positively invariant deviation tube $\mathbb Z_{xi}$. It leaves $k_{di}$ undefined for the general compact interval $\mathbb W_i$.

**Physical control and message update.** The plant obeys $\dot p_i=v_i$, $\dot v_i=u_i+d_i$, $d_i\in\mathbb W_i$. Its nominal counterpart omits $d_i$. Applied to contemporaneous actual or nominal states, $E_i$ gives (4) or (5). Velocity error uses the corresponding $v_i-v_0$. On the continuous sliding surface, (8)–(10) relate $s_i=\bar e_i+\int_0^t k_i\bar e_i(\tau)\,d\tau$ and $S_i=\beta^{i-f}s_f-s_i$ to $\dot{\bar e}_i=-k_i\bar e_i$. The prediction imposes its surface equality at $H$.

Algorithm 1 initializes $\bar u_i^a(k\mid0)=0$, $\bar x_i^a(0\mid0)=x_i(t)$ as printed, then coasts by Euler propagation. It initializes $\widehat v_i(0)=v_i(0)$ and gives no later use or explicit initial follower $s_i^a$ array. Followers send assumed states and slides to their out-neighbors. When a follower's initial slide is needed as a message it must be supplied. At the old assumed endpoint set $e^a_H=E_i(x^a_{i,H},\{x^a_{j,H}\})$ and compute (17)

$$u_v=\frac{\sum_{j\in I}(Dx^a_{j,H}-Dx^a_{i,H})-m k_i e^a_H}{h_i\sum_{j\in I}(i-j)}.$$

A zero divisor leaves the extension undefined while the local rows (14) remain meaningful. The virtual input is constructed beyond the $H$ input decisions. With $+$ denoting the next update, use $x^{a,+}_{i,k}=x^*_{k+1}$ and $s^{a,+}_{i,k}=s^*_{k+1}$ for $k<H$. Shift $u^*_{k+1}$ for $k<H-1$, append $u_v$ at $H-1$, and append $s^{a,+}_{i,H}=0$. Displayed (16) gives $x^{a,+}_{i,H}=A_dx^a_{i,H}+B_du_v$. Algorithm 1 instead prints $A_dx^{a,+}_{i,H-1}+B_d\bar u_i^*(H-1\mid t+1)$. The frozen version selects (16). Advance $\bar x_i(t+1)=A_d\bar x_i(t)+B_du^*_0$ and apply (12), $u_{\rm act}=u^*_0+K(x_i(t)-\bar x_i(t))$.

**Finite specialization.** One follower receives a constant-speed leader’s trajectory. The disturbance set is the singleton zero, so its image in the tightened input constraint is also zero. The plant holds acceleration between samples; nominal position uses the Euler transition. For every executed step report \(L_t\leq\min J_i(t)\leq U_t\) and the relative gap \((U_t-L_t)/(1+|U_t|)\) for the corresponding horizon.

# Single-horizon interval predictive control for a mixed platoon

Solve equation (50) jointly for the control and state sequences. Propagate the reachable intervals using the supplied lifting function, offline model sets and error bounds, verify the original state and input constraints, and report the objective and a verifiable bound.

## Physical quantities, inputs and decisions

At time $k$, vehicle 0 is the external head vehicle, vehicle 1 is the controlled connected and automated vehicle, and vehicles $2,\ldots,n$ are human-driven. Write $d=2n$, $m=n_z>d$ and $\bar x=x(k)$. The physical coordinates in vehicle order are $(s_j,v_j)$ with $s_j=p_{j-1}-p_j$. The scalar control is vehicle 1’s acceleration. The measured disturbance is $\bar\epsilon=v_0(k)$, the scalar $\vartheta$ is an additive non-time-delay attack on the command, and $\omega\in\mathbb R^d$ is unobserved physical noise. Equation (13) assumes $|\epsilon|\le e$, $|\vartheta|\le h$ and $|\omega|\le\omega_{\max}$ componentwise, with $e=\epsilon_{\max}$ and $h=\vartheta_{\max}$.

Choose jointly $u_i=u(i\mid k)\in\mathbb R$ for $i=0,\ldots,N-1$ and $x_j=x(j\mid k)\in\mathbb R^d$ for $j=1,\ldots,N$. The repeated stage reference is $r=(s_1^*,v_1^*,\ldots,s_n^*,v_n^*)^\top$ evaluated at $k$. With common deviation limits $D_s,D_v$ and command magnitude limit $U_m$, put

$$D_x=\mathbf1_n\otimes(D_s,D_v)^\top,\quad X_l=r-D_x,\quad X_u=r+D_x,\quad \mathcal X=[X_l,X_u],\quad \mathcal U=[-U_m,U_m].$$

Use $Q_x=\operatorname{diag}(\rho_s,\rho_v)$ and $Q=\operatorname{blkdiag}_{j=1}^n(\xi^{j-1}Q_x)$ with $0<\xi\le1$. The printed definition gives scalar $R,\rho_s,\rho_v$ without additional general sign restrictions.

## Fixed model sets

Write $\langle c,G\rangle=\{c+G\beta:\|\beta\|_\infty\le1\}$ for a vector zonotope. A matrix zonotope has elements $C+\sum_a\beta_aG_a$, one independent coefficient in $[-1,1]$ for each generator matrix. The offline collection uses persistently exciting control, disturbance and attack sequences $U,E,F$, each with $T+1$ entries, and a measured $d\times(T+1)$ state record $X$. The fixed lift $\phi(x)=[x;g(x)]$ retains all physical coordinates. Its encoder has affine layers with hidden ReLUs and an affine output. Apply it columnwise to form $Z$. Minus slices use columns $1,\ldots,T$ and plus slices use columns $2,\ldots,T+1$. In addition to the collection condition, require $D=\operatorname{col}(Z_-,U_-,E_-,F_-)$ to have rank $m+3$ and $Z_+$ to have rank $m$. Here $\operatorname{col}$ stacks its arguments vertically.

Let $s=\sigma_{\max}\in\mathbb R^m$, $v=\varrho_{\max}\in\mathbb R^d$, $S=\langle0,\operatorname{diag}s\rangle$ and $V_e=\langle0,\operatorname{diag}v\rangle$. The history matrix zonotopes $\mathcal M_\sigma,\mathcal M_\varrho$ each have zero center. For every output row $j$ and transition $t$, one generator contains $s_j$ or $v_j$ at $(j,t)$ and zeros elsewhere. Under (39)–(40), the models are

$$\mathcal K=(Z_+-\mathcal M_\sigma)D^\dagger\subset\mathbb R^{m\times(m+3)},\qquad \mathcal C=(X_+-\mathcal M_\varrho)Z_+^\dagger\subset\mathbb R^{d\times m}.$$

The dagger denotes the Moore–Penrose pseudoinverse. These sets enclose data-consistent matrices for $z^+=[A\ B\ H\ J][z;u;\epsilon;\vartheta]+\sigma$ and $x^+=Cz^++\varrho$. The offline quantities are fixed during optimization. Equation (45) specifies $U_i=\langle u_i,0\rangle=\{u_i\}$, $E_k=\langle\bar\epsilon,e\rangle=[\bar\epsilon-e,\bar\epsilon+e]$ and $F_a=\langle0,h\rangle=[-h,h]$. The prediction interval for disturbance is centered at the measurement. The absolute bound in (13) is centered at zero.

## Printed problem

Let $L_i=\hat{\mathcal R}^z(i\mid k)$ and $Y_i=\hat{\mathcal R}(i\mid k)$. In the following display, (50b)–(50f) hold **for every** $i=0,\ldots,N-1$. Rows (50g)–(50h) hold once. The symbol $\oplus$ denotes Minkowski addition.

$$\begin{aligned}
\min_{(u_i)_{i=0}^{N-1},\,(x_j)_{j=1}^N}\quad &\sum_{i=0}^{N-1}\big[(x_{i+1}-r)^\top Q(x_{i+1}-r)+R u_i^2\big] &&(50\mathrm a)\\
L_{i+1}&=\mathcal K(L_i\times U_i\times E_k\times F_a)\oplus S &&(50\mathrm b)\\
Y_{i+1}&=\mathcal C L_{i+1}\oplus V_e &&(50\mathrm c)\\
\ell_{i+1}&\ge X_l,\qquad b_{i+1}\le X_u &&(50\mathrm d)\\
x_{i+1}&\ge\ell_{i+1},\qquad x_{i+1}\le b_{i+1} &&(50\mathrm e)\\
u_i&\in\mathcal U &&(50\mathrm f)\\
x_0&=\bar x &&(50\mathrm g)\\
Y_0&=\langle\bar x,0\rangle &&(50\mathrm h).
\end{aligned}$$

Between (50c) and (50d), (49) gives $[\ell_j,b_j]=\operatorname{interval}(Y_j)$. For a physical zonotope $Y_j=\langle c_j,G_j\rangle$, (5) gives $\ell_j=c_j-\sum_a|G_j[:,a]|$ and $b_j=c_j+\sum_a|G_j[:,a]|$ coordinatewise. With the candidate command fixed, the products range over all allowed matrix and argument combinations and the sums over all additive errors. The whole resulting box must satisfy (50d). The optimizer selects a physical point in that box for (50e) and (50a). The next predictor uses $L_{i+1}$. Equation (50) replaces (48)’s set-membership conditions and adds no nominal trajectory equality or terminal row.

Only $Y_0$ is explicitly initialized as a set in (50). On the supplied inputs, the fixed pointwise map gives the derived $L_0=\{\phi(\bar x)\}$. Projection error first enters at stage one. The general ordinary-zonotope enclosure and generator reduction for a product with an uncertain matrix are unspecified in the supplied source.

## Exact construction for the ten synthetic inputs

The small cases use $(d,N)=(34,3)$, the medium cases $(6,2)$ and the large cases $(6,3)$. In every case $m=d+1$, $\phi(x)=[x;|x_1|]$ with $x_1$ the first physical coordinate, $\bar\epsilon=0$, $s=(\mathbf1_d^\top,\lambda)^\top$, $\lambda\in\{5,6\}$ and $v=\mathbf1_d$. Define $f(z)=\max(|z_1|,|z_m|)+\sum_{j=2}^d|z_j|$, $M_0=f(\phi(\bar x))$ and $\kappa=2/3$. For each stage compute

$$a=1+M_i+|u_i|+e+h,\qquad M_{i+1}=(\lambda+d-1)a,\qquad B_{i+1}=(\lambda+d)a+1.$$

The **predictor product before additive error** has center $\kappa u_i e_1^{(m)}$ and halfwidths $s(a-1)$, where $e_1^{(p)}$ is the first coordinate vector in dimension $p$. Adding $S$ gives the propagated lifted box $L_{i+1}$ with halfwidths $sa$. On that new lifted box the **projection product before additive error** has center $c=\kappa u_i e_1^{(d)}$ and common halfwidth $(\lambda+d)a$. Adding $V_e$ gives the propagated physical box $Y_{i+1}$ with endpoints $\ell_{i+1}=c-B_{i+1}\mathbf1_d$ and $b_{i+1}=c+B_{i+1}\mathbf1_d$. Exactness follows from nested, concentric predictor images at fixed command. For projection, every physical corner of the lifted box can be paired with $z_m=\lambda a$ to attain $f(z)=M_{i+1}$. Independent row intervals about all $2^d$ corners overlap and cover the entire enlarged box.

The synthetic inputs have positive weights and signed accelerations in \([-3,3]\). Only the first spacing reference is nonzero. Apply the containment and signed acceleration constraints at every prediction step. Return the signed command sequence, the chosen state at each step, the original summed cost, a global lower bound and the first command. The online controller subsequently remeasures the state. Each supplied instance covers one horizon.

Source: Li et al., *Robust Nonlinear Data-Driven Predictive Control for Mixed Vehicle Platoons via Koopman Operator and Reachability Analysis*, arXiv:2502.16466v2, physical PDF pp. 4–6, 8, 10–18.

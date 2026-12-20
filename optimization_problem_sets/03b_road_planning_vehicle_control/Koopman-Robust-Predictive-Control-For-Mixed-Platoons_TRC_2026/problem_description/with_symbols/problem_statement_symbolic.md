# Receding-horizon control of a mixed platoon

At time $k$, vehicle 0 is the external head vehicle, vehicle 1 is the controlled connected and automated vehicle, and vehicles $2,\ldots,n$ are human-driven. Write $d=2n$, $m=n_z>d$ and $\bar x=x(k)$. The physical coordinates in vehicle order are $(s_j,v_j)$ with $s_j=p_{j-1}-p_j$. The scalar control is vehicle 1’s acceleration. The measured disturbance is $\bar\epsilon=v_0(k)$, the scalar $\vartheta$ is an additive non-time-delay attack on the command, and $\omega\in\mathbb R^d$ is unobserved physical noise. Assume $|\epsilon|\le e$, $|\vartheta|\le h$ and $|\omega|\le\omega_{\max}$ componentwise, with $e=\epsilon_{\max}$ and $h=\vartheta_{\max}$.

Let $N_s$ be the final control instant. At each $k=0,\ldots,N_s$, vehicle 1 applies only the first command $u^*(0\mid k)$ of the current optimal sequence. At the next control instant, the new measured state is the starting point for replanning. Over the $N$-step prediction horizon at $k$, choose jointly $u_i=u(i\mid k)\in\mathbb R$ for $i=0,\ldots,N-1$ and $x_j=x(j\mid k)\in\mathbb R^d$ for $j=1,\ldots,N$. The repeated stage reference is $r=(s_1^*,v_1^*,\ldots,s_n^*,v_n^*)^\top$ evaluated at $k$. With common deviation limits $D_s,D_v$ and command magnitude limit $U_m$, put

$$D_x=\mathbf1_n\otimes(D_s,D_v)^\top,\quad X_l=r-D_x,\quad X_u=r+D_x,\quad \mathcal X=[X_l,X_u],\quad \mathcal U=[-U_m,U_m].$$

Use $Q_x=\operatorname{diag}(\rho_s,\rho_v)$ and $Q=\operatorname{blkdiag}_{j=1}^n(\xi^{j-1}Q_x)$ with $0<\xi\le1$. The weights $R,\rho_s,\rho_v$ are scalars.

Write $\langle c,G\rangle=\{c+G\beta:\|\beta\|_\infty\le1\}$ for a vector zonotope. A matrix zonotope has elements $C+\sum_a\beta_aG_a$, one independent coefficient in $[-1,1]$ for each generator matrix. The offline collection uses persistently exciting control, disturbance and attack sequences $U,E,F$, each with $T+1$ entries, and a measured $d\times(T+1)$ state record $X$. The fixed lift $\phi(x)=[x;g(x)]$ retains all physical coordinates. Its encoder has affine layers with hidden ReLUs and an affine output. Apply it columnwise to form $Z$. Minus slices use columns $1,\ldots,T$ and plus slices use columns $2,\ldots,T+1$. In addition to the collection condition, require $D=\operatorname{col}(Z_-,U_-,E_-,F_-)$ to have rank $m+3$ and $Z_+$ to have rank $m$. Here $\operatorname{col}$ stacks its arguments vertically.

Let $s=\sigma_{\max}\in\mathbb R^m$, $v=\varrho_{\max}\in\mathbb R^d$, $S=\langle0,\operatorname{diag}s\rangle$ and $V_e=\langle0,\operatorname{diag}v\rangle$. The history matrix zonotopes $\mathcal M_\sigma,\mathcal M_\varrho$ each have zero center. For every output row $j$ and transition $t$, one generator contains $s_j$ or $v_j$ at $(j,t)$ and zeros elsewhere. The prediction and projection matrix sets are

$$\mathcal K=(Z_+-\mathcal M_\sigma)D^\dagger\subset\mathbb R^{m\times(m+3)},\qquad \mathcal C=(X_+-\mathcal M_\varrho)Z_+^\dagger\subset\mathbb R^{d\times m}.$$

The dagger denotes the Moore–Penrose pseudoinverse. These sets enclose data-consistent matrices for $z^+=[A\ B\ H\ J][z;u;\epsilon;\vartheta]+\sigma$ and $x^+=Cz^++\varrho$. The offline quantities are fixed during optimization. Set $U_i=\langle u_i,0\rangle=\{u_i\}$, $E_k=\langle\bar\epsilon,e\rangle=[\bar\epsilon-e,\bar\epsilon+e]$ and $F_a=\langle0,h\rangle=[-h,h]$. The prediction interval for disturbance is centered at the measurement. The absolute bound is centered at zero.

Let $L_i$ and $Y_i$ denote the lifted and physical reachable sets, respectively, with $L_0=\{\phi(\bar x)\}$. The operator $\oplus$ denotes Minkowski addition. The stage constraints apply at every $i=0,\ldots,N-1$.

$$\begin{aligned}
\min_{(u_i)_{i=0}^{N-1},\,(x_j)_{j=1}^N}\quad &\sum_{i=0}^{N-1}\big[(x_{i+1}-r)^\top Q(x_{i+1}-r)+R u_i^2\big]\\
L_{i+1}&=\mathcal K(L_i\times U_i\times E_k\times F_a)\oplus S\\
Y_{i+1}&=\mathcal C L_{i+1}\oplus V_e\\
\ell_{i+1}&\ge X_l,\qquad b_{i+1}\le X_u\\
x_{i+1}&\ge\ell_{i+1},\qquad x_{i+1}\le b_{i+1}\\
u_i&\in\mathcal U\\
x_0&=\bar x\\
Y_0&=\langle\bar x,0\rangle.
\end{aligned}$$

$[\ell_j,b_j]$ is the coordinatewise interval hull of $Y_j$. For $Y_j=\langle c_j,G_j\rangle$, $\ell_j=c_j-\sum_a|G_j[:,a]|$ and $b_j=c_j+\sum_a|G_j[:,a]|$. Products range over all allowed combinations of matrices and arguments, and sums over all allowed additive errors.

# Battery electric bus scheduling, charging and distribution network operation

Given service start and end times $a_i,b_i$, service and deadhead durations $\tau_i,h_i$ and unit bus price $k$, choose binary arcs $x_{ij}$ for departures, service connections and returns. Each service has exactly one incoming and one outgoing arc, with $x_{ii}=0$. For distinct services require $b_i+\tau_i+h_i\le a_j+M(1-x_{ij})$ with given large $M$. Minimize procurement on departure arcs, $k\sum_{o,i}x_{oi}$.

Fix the selected first-stage schedule. The operator jointly chooses the charging plan, capacitor injections, other network operating decisions for each scenario, and demand-response offers. The charging plan and the reactive power injected by capacitors at each node in each period are common to all scenarios. Consider both individual connection ratings alone and individual ratings combined with shared station limits.

Use $\mathcal T=\{0,2,\ldots,1438\}$ in minutes, $N=|\mathcal T|$. For $i\to j$ the window at the designated terminal of $i$ is $[b_i+h_i,a_j-h_j]$. For first and last services $f,l$ the depot window is $[b_l+\tau_l^{\rm S2D},1440+a_f-\tau_f^{\rm O2S}]$ modulo $1440$, with return and outbound durations respectively. Count each sample once. At station $n$ opportunity $e$ has $0\le p_{et}\le K_n$ inside its window and zero outside, with $E_e=\sum_t p_{et}/N$. Shared limits also require $\sum_{e\text{ at }n}p_{et}\le K_n$.

Battery capacity and allowed fractions determine upper and lower bounds $H,L$. Departure energy is $H$, service end energy $z_i$ and return energy $r$. Write $d_f,v_i,h^\prime_{ij},d_l^\prime$ for outbound, service, connection and return consumption. Let $B_f=H-d_f-v_f$ and $B_j=z_i+E_i-h^\prime_{ij}-v_j$ for each selected connection. Require

$$L\le B_i\le H,\quad z_i\le B_i,\quad L\le z_i+E_i\le H\ (i\to j),\quad L\le r\le z_l-d_l^\prime\le H,\quad r+E_{\rm dep}\ge H.$$

In scenario $w$, aggregator $g$ chooses curtailment $C_t$, recovery $S_t$ and unserved energy $U$ only for its registered consumers $b$. Other responses are zero. Given active baseline $d_{bt}$, offer $\lambda_{gtw}$ and compensation rates $c_{bt},\nu_b$, each $g,w$ minimizes

$$\sum_{b\text{ registered with }g}\sum_t[(c_{bt}-\lambda_{gtw})C_t+\nu_b U],\quad 0\le C_t,S_t\le\Phi_b d_{bt},\quad \sum_t S_t\le\sum_t C_t\le\Lambda_b\sum_t d_{bt},\quad U=\sum_t(C_t-S_t).$$

The operator may choose among tied optimal responses. The grid supplies all nodal charging $H_{bt}$. Let $Q^{\rm CAP}_{bt}$ denote capacitor injection and $\bar G_{bw}$ the photovoltaic nameplate capacity at node $b$ in scenario $w$. When a time-dependent solar availability profile $\eta_{bwt}$ is given, photovoltaic output in period $t$ satisfies $0\le G_{bwt}\le\eta_{bwt}\bar G_{bw}$. Zero availability implies zero output. When only the nameplate capacity is given, $\eta_{bwt}=1$ in all periods. Net demands and radial branch flows satisfy, at each time in each scenario,

$$\begin{aligned}p_{bwt}&=d_{bt}+\sum_g(S_{gbwt}-C_{gbwt})-G_{bwt}+H_{bt},\quad q_{bwt}=D^Q_{bt}-Q^{\rm CAP}_{bt},\\P_{b+1}&=P_b-r_b I_b-p_b,\quad Q_{b+1}=Q_b-x_b I_b-q_b,\\ V_{b+1}&=V_b-2(r_bP_b+x_bQ_b)-(r_b^2+x_b^2)I_b,\quad V_bI_b\ge P_b^2+Q_b^2.\end{aligned}$$

Here $r_b,x_b$ denote resistance and reactance and $V_b,I_b$ squared voltage and current magnitudes. Terminal flows equal terminal net demands. For market prices $m_{tw}$ and probabilities $\rho_w$, minimize expected purchases and incentive payments

$$\sum_{w,b,t}\rho_w\left(m_{tw}p_{bwt}+\sum_g\lambda_{gtw}C_{gbwt}\right).$$

In the relaxed charging case, allow nonnegative power outside the windows and apply individual ratings only in the windows. Consider both hard voltage limits and a variant penalizing the positive shortfall of squared voltage below its lower limit at the given rate.

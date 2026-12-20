# 混合车队的加速度与安全间距规划

在采样时刻 k 进行一次完整 GP-MPC 更新。令 m=N_a 为确定性 AV 的数量，按从前向后的顺序编号 j=1,…,m，唯一的人工驾驶车 H 位于第 m 辆 AV 后方。采样时刻 i=k+r 对应观测后 rT 秒。令控制区间起点集合 I={k,…,k+N−1}，状态时刻集合 S={k,…,k+N}，未来速度跟踪集合 F={k+1,…,k+N}。在 I 上选择 AV 加速度 uᵢʲ，在 S 上确定 AV 位置 pᵢʲ、速度 vᵢʲ 和 HV 位置均值 Mᵢ、方差 Vᵢ，在 I 上确定 HV 名义速度 hᵢ，并满足下列约束。参考速度 ρᵢ、上下界、Δ、p_def、T、模型参数以及正标量权重 R、Q₁、Q₂ 均为给定数据。

$$\min J=R\sum_{i\in I}\sum_{j=1}^{m}(u_i^j)^2+Q_1\sum_{i\in F}(v_i^1-\rho_i)^2+Q_2\sum_{i\in F}\sum_{j=2}^{m}(v_i^j-v_i^{j-1})^2.$$

将 pₖʲ、vₖʲ 固定为各辆 AV 的当前实测状态，hₖ 固定为 HV 的当前实测速度，Mₖ 取 HV 实测位置，Vₖ=0。对 ℓ=1,…,4，将 hₖ₋ₗ 和 vₖ₋ₗᵐ 分别固定为 HV 和末辆 AV 对应时刻的历史速度。对每个 i∈I 施加

$$v_{i+1}^j=v_i^j+Tu_i^j,\qquad p_{i+1}^j=p_i^j+Tv_i^j\quad(j=1,\ldots,m),\qquad h_i=\sum_{\ell=1}^4\bigl(b_\ell v_{i-\ell}^{m}-c_\ell h_{i-\ell}\bigr).$$

在 i=k 时，ARX 方程检验历史数据与实测 hₖ 是否一致。对目标时刻为 t 的训练记录，输入取 t−1 时刻的速度对，标量目标取 t 时刻 HV 实测速度减去同一时刻的四阶滞后名义预测。令 aₛ 为第 s 个训练输入，g 为 n 个目标组成的列向量，α=σ_f²，τ=σ² 为拟合模型中单位阵的系数。每个输入的维数恒为 2，与车辆数 m 无关。零均值完整 GP 定义为

$$\kappa(a,b)=\alpha\exp[-(a-b)^\top L^{-1}(a-b)/2],\quad K_{st}=\kappa(a_s,a_t),\quad A=K+\tau I_n,\quad q_s(x)=\kappa(a_s,x).$$

对每个 i∈I，从实测历史或本次候选轨迹取 x=(hᵢ₋₁,vᵢ₋₁ᵐ)。后验和位置递推为

$$\mu^d(x)=q(x)^\top A^{-1}g,\qquad \Sigma^d(x)=\alpha-q(x)^\top A^{-1}q(x),$$

$$M_{i+1}=M_i+T[h_i+\mu^d(x)],\qquad V_{i+1}=V_i+T^2\Sigma^d(x).$$

从首个区间开始，位置方差按后验方差累加，递推式省略了位置与速度的协方差项。对每个 i∈S 施加

$$v_{\min}\le v_i^j\le v_{\max}\ (1\le j\le m),\quad p_i^{j-1}-p_i^j\ge\Delta\ (2\le j\le m),\quad p_i^m-M_i\ge\Delta+\Phi^{-1}(p_{\rm def})\sqrt{V_i}.$$

其中 Φ 为标准正态分布函数，0<p_def<1，额外距离 Δ_ext=0，两类间距约束都允许取等号。对每个 i∈I 和 j=1,…,m 施加 u_min≤uᵢʲ≤u_max。

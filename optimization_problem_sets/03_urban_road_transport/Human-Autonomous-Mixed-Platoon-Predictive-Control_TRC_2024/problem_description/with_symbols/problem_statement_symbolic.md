Consider one full-GP MPC update at sample k. Write m=N_a for the number of deterministic AVs, j=1,…,m in front-to-rear order, and H for the single human driver’s vehicle behind AV m. Suppress the conditioning index |k. Sample i=k+r is rT seconds after the observation. Define the interval set I={k,…,k+N−1}, snapshot set S={k,…,k+N}, and future tracking set F={k+1,…,k+N}. Choose AV accelerations uᵢʲ on I, with AV positions pᵢʲ and speeds vᵢʲ on S, nominal HV speeds hᵢ on I, and HV position means Mᵢ and variances Vᵢ on S constrained as follows. References ρᵢ, bounds, Δ, p_def, T, model parameters and positive scalar weights R,Q₁,Q₂ are fixed.

$$\min J=R\sum_{i\in I}\sum_{j=1}^{m}(u_i^j)^2+Q_1\sum_{i\in F}(v_i^1-\rho_i)^2+Q_2\sum_{i\in F}\sum_{j=2}^{m}(v_i^j-v_i^{j-1})^2.$$

Fix pₖʲ,vₖʲ to the measured AV states, hₖ to the measured HV speed, Mₖ to the measured HV position and Vₖ=0. Bind hₖ₋ₗ and vₖ₋ₗᵐ to the recorded HV and last-AV speeds for ℓ=1,…,4. For every i∈I impose

$$v_{i+1}^j=v_i^j+Tu_i^j,\qquad p_{i+1}^j=p_i^j+Tv_i^j\quad(j=1,\ldots,m),\qquad h_i=\sum_{\ell=1}^4\bigl(b_\ell v_{i-\ell}^{m}-c_\ell h_{i-\ell}\bigr).$$

At i=k the ARX row checks consistency with the measured hₖ. For a training record with target sample t, its input is the pair at t−1 and its scalar target is measured HV speed at t minus the four-lag nominal prediction at t. Let aₛ be training input s, g the column of the n targets, α=σ_f² and τ=σ², the fitted coefficient of the identity. The recorded inputs have two components regardless of m. For the zero-mean full GP define

$$\kappa(a,b)=\alpha\exp[-(a-b)^\top L^{-1}(a-b)/2],\quad K_{st}=\kappa(a_s,a_t),\quad A=K+\tau I_n,\quad q_s(x)=\kappa(a_s,x).$$

For each i∈I use x=(hᵢ₋₁,vᵢ₋₁ᵐ) from the observed history or the current candidate trajectory. The posterior and the position updates are

$$\mu^d(x)=q(x)^\top A^{-1}g,\qquad \Sigma^d(x)=\alpha-q(x)^\top A^{-1}q(x),$$
$$M_{i+1}=M_i+T[h_i+\mu^d(x)],\qquad V_{i+1}=V_i+T^2\Sigma^d(x).$$

These equations use the posterior variance from the first interval and omit a position–velocity covariance term. For every i∈S impose

$$v_{\min}\le v_i^j\le v_{\max}\ (1\le j\le m),\quad p_i^{j-1}-p_i^j\ge\Delta\ (2\le j\le m),\quad p_i^m-M_i\ge\Delta+\Phi^{-1}(p_{\rm def})\sqrt{V_i}.$$

Here Φ is the standard normal CDF, 0<p_def<1, and Δ_ext=0. Equality is allowed in both gap rows. For every i∈I and j=1,…,m impose u_min≤uᵢʲ≤u_max.

The approved objective uses N controls and N future tracking samples. The displayed v1 (19a) and v2 (17a) have the same effort endpoint but add exactly Q₁(vₖ₊ₙ₊₁¹−ρₖ₊ₙ₊₁)² + Q₂∑ⱼ₌₂ᵐ(vₖ₊ₙ₊₁ʲ−vₖ₊ₙ₊₁ʲ⁻¹)², where the terminal subscript is k+N+1. The displayed constraints leave the terminal row domains unresolved. The executable edition ends at k+N and uses the first N future references. Exact global optimality is documented for its ten verified synthetic inputs.

Bayesian dynamic pricing of finite inventory with a hidden Poisson arrival rate

Data and information. Let x₀∈{0,1,…} be finite, α>0, K∈{1,2,…}, a₀,b₀∈(0,∞)^K and w₀∈[0,1]^K with Σ_k w₀ₖ=1. The reservation CDF F has nonnegative support, differentiable density f on the positive half-line and nondecreasing hazard ρ=f/q, where q=1−F and q>0 in the ratio. Draw λ once with density h(λ)=Σ_{k=1}^K w₀ₖ b₀ₖ^{a₀ₖ}λ^{a₀ₖ−1}e^{−b₀ₖλ}/Γ(a₀ₖ), λ>0. Its mean is μ₀=Σ_k w₀ₖa₀ₖ/b₀ₖ and its variance is Σ_k w₀ₖa₀ₖ(a₀ₖ+1)/b₀ₖ²−μ₀². Given λ, arrivals are Poisson of rate λ. An independent reservation price at least as large as the prevailing price causes a one-unit purchase if x>0. Only purchases are observed.

State and decision. For purchase times T_j define n_t=Σ_j 1{T_j≤t}, x_t=x₀−n_t, τ₀=inf{t:x_t=0}, and u_t=∫₀ᵗq(p_v)dv through depletion. Set z_t=(x_t,a_t,b_t,w_t), z₀=z, a_{t,k}=a₀ₖ+n_t and b_{t,k}=b₀ₖ+u_t. Choose π∈Π, the measurable state feedbacks real-valued for positive inventory and satisfying π(0,a,b,w)=+∞. Post p_t=π(z_t), with a sale earning the price in force immediately beforehand.

Write m_k=a_k/b_k and μ(z)=Σ_k w_km_k. A sale gives z′=(x−1,a+1,b,w′), w′_k=w_km_k/μ. The conditional sale intensity is λq(p), and its predictive intensity is μq(p). Between sales dw_k=q(p)w_k(μ−m_k)dt.

Objective. For t∈[0,∞), maximize over π by taking

J*(z)=sup_{π∈Π} J^π(z),
J^π(z)=E_{z,π}[Σ_{j:T_j≤τ₀} e^{−αT_j}p_{T_j−}]=E_{z,π}[∫₀^{τ₀} e^{−αt}p_t λq(p_t)dt].

The expectation includes λ. If x=0 then J^π=J*=0.

# 随机续航与交通均衡下的充电站选址和设备配置

**路网与决策。** 令 \(K,A,W,N,P^w\) 分别表示节点、路段、起讫点对、车辆类别以及起讫点对 \(w\) 的路径集合。按动力类型识别电动车与汽油车类别。计算距离时保留路径上各次通行的顺序，计算流量和时间时使用二元路段成员指示量 \(\delta_{a,p}^w\)。规划向量为 \(X=(x,u,y)\)，其中 \(x_k\) 表示建站，\(u_k\) 表示设备台数，\(y_p^{w,n}\) 表示为该类车辆启用路径。可行规划集合 $\Omega$ 要求 $x_k,y_p^{w,n}\in\{0,1\}$，$u_k\in\{0,\ldots,m\}$ 且 $u_k\le mx_k$。

车辆从满电状态出发，已设充电站将路径分成长度为 $l_{s,p}^w$ 的各段。同一行程各段共用满电续航 $D^n$ 的同一实现，其分布函数为 $G^n$。要求 $G^n(\max_s l_{s,p}^w)\le\alpha+1-y_p^{w,n}$。

**出行均衡。** 各需求相互独立，满足 \(Q^{w,n}\sim\mathrm{Pois}(q^{w,n})\) 且 \(q^{w,n}>0\)。给定 \(X\)，\(\Theta(X)\) 要求流量守恒且 \(0\le f_p^{w,n}\le M y_p^{w,n}\)。各路径实际流量相互独立，满足 \(F_p^{w,n}\sim\mathrm{Pois}(f_p^{w,n})\)。路段流量 \(Q_a=\sum_{w,p,n}\delta_{a,p}^w F_p^{w,n}\) 的边缘分布为泊松分布，均值为 \(q_a=\sum_{w,p,n}\delta_{a,p}^w f_p^{w,n}\)。将求和限制到指定类别得到该类路段均值，限制到汽油车类别得到 \(q_a^g\)。不同路段可因共享路径流量而相关。

均衡流量满足 \(f\in\arg\min_{g\in\Theta(X)} Z(g)\)。各流量与时间均按 \(g\) 求值时，目标函数为

\[Z(g)=-\sum_{w,n}q^{w,n}\,\mathbb E[\min_{p\in P^w}t_p^w\mid\mathbf t^w(g)]+\sum_a q_a t_a(q_a)-\sum_a\int_0^{q_a}t_a(q_a)\,dq.\]

以 \(f_p^{w,n}=q^{w,n}\mathbb P_p^{w,n}(\mathbf t^w(f))\) 描述均衡份额，其中 \(\mathbb P_p^{w,n}=\Pr(t_p^w\le t_l^w\ \forall l\ne p\mid y_p^{w,n}=1)\)，比较范围为 \(P^w\) 中的其他路径。各路段具有相互独立的路段感知误差 \(\varepsilon_a\sim\mathcal N(0,(\phi t_a^0)^2)\)，各车辆类别使用相同的分布设定。重叠路径共享相应路段的误差。

**时间、到达率与排放。** 记 \(\kappa_a=0.15t_a^0/C_a^4\)。于是 \(t_a(q_a)=t_a^0+\kappa_a q_a^4\)，\(\hat t_a=t_a(q_a)+b_{2a}q_a\)，\(t_p^w=\sum_a\delta_{a,p}^w\hat t_a\)。二阶泰勒近似提供泊松修正所需的系数。在实例给定的展开点 \(s_a\)，\(b_{2a}=t_a''(s_a)/2=6\kappa_a s_a^2\)。道路时间用于路径选择。路段上每辆汽油车的平均一氧化碳排放量为 \(e_a^g=11.063927\,\hat t_a\exp(0.008493\,l_a/\hat t_a)\)。

对每条电动车路径，从终点处的平均路径流量开始，沿反方向将累计流量均分给可达的较早充电位置或满电起点。按站点 \(k\) 汇总各电动车路径上充电位置的累计流量，得到 \(\lambda_k\)。分配到起点即终止。可达要求为 $G^n(l)<\alpha$，其中 $l$ 是相应行驶距离。对正到达率和允许的整数台数，令 \(a_1=1\)、\(a_j=1+(\mu/\lambda)(j-1)a_{j-1}\) 以及

\[W(u,\lambda,\mu)=\frac{1}{\mu}+\frac{\lambda}{(u\mu-\lambda)^2[a_u+\lambda/(u\mu-\lambda)]}.\]

公式中 \(\mu\) 采用服务率单位，充电服务时间服从指数分布，\(W_k=W(u_k,\lambda_k,\mu_k)\) 包含服务时间。

**规划目标。** 令 \(c_k,h_k\) 分别为建站固定费和单台设备安装费，\(v_1\) 为单位时间价值，\(v_2\) 为一氧化碳单价。在 \(X\in\Omega\) 与相应下层最优流量 \(f\) 上最小化

\[\mathrm{PI}=\sum_k(c_k x_k+h_k u_k)+v_1\left(\sum_{w,p,n}t_p^w f_p^{w,n}+\sum_k\lambda_k W_k\right)+v_2\sum_a q_a^g e_a^g.\]

若下层有多个最优流量，规划者可在其中选择。各成本项直接采用实例给定的相容单位。

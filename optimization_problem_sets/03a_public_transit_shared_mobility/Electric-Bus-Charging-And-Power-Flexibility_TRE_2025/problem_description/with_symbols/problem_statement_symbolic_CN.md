# 电动公交车排班、充电与配电网调度

给定服务班次 $i$ 的起止时刻 $a_i,b_i$、服务和空驶时长 $\tau_i,h_i$ 及单车购置价 $k$。二元变量 $x_{ij}$ 表示出场、班次接续或回场。每个服务班次恰有一条入弧和一条出弧，$x_{ii}=0$。不同服务班次间要求 $b_i+\tau_i+h_i\le a_j+M(1-x_{ij})$，其中 $M$ 是给定大常数。最小化出场弧对应的购车成本 $k\sum_{o,i}x_{oi}$。

固定第一阶段选定的排班，联合决定充电计划、电容器无功注入量、各情景的其余电网运行决策和需求响应报价。充电计划和各节点各时段的电容器无功注入量在所有情景下相同。分别考虑仅限制每个充电连接功率和同时限制全站总功率两种情形。

取两分钟网格 $\mathcal T=\{0,2,\ldots,1438\}$，$N=|\mathcal T|$。接续 $i\to j$ 在 $i$ 的指定终点站可充电的窗口为 $[b_i+h_i,a_j-h_j]$。首末班为 $f,l$ 时，车场窗口为 $[b_l+\tau_l^{\rm S2D},1440+a_f-\tau_f^{\rm O2S}]$ 对 $1440$ 取模，两项时长分别为回场和出场时间。每个采样点只计一次。充电机会 $e$ 在站点 $n$ 的窗口内满足 $0\le p_{et}\le K_n$，窗外为零，$E_e=\sum_t p_{et}/N$。共享容量时还要求 $\sum_{e\text{ at }n}p_{et}\le K_n$。

电池容量和允许比例确定电量上下限 $H,L$。出场电量为 $H$，班次结束和回场电量为 $z_i,r$。以 $d_f,v_i,h^\prime_{ij},d_l^\prime$ 分别表示出场、服务、接续和回场耗电。定义 $B_f=H-d_f-v_f$，对选中接续定义 $B_j=z_i+E_i-h^\prime_{ij}-v_j$。要求

$$L\le B_i\le H,\quad z_i\le B_i,\quad L\le z_i+E_i\le H\ (i\to j),\quad L\le r\le z_l-d_l^\prime\le H,\quad r+E_{\rm dep}\ge H.$$

各情景 $w$ 下，聚合商 $g$ 仅对登记用户 $b$ 选择削减 $C_t$、回补 $S_t$ 和未供电量 $U$，其余响应为零。记有功基线为 $d_{bt}$，报价为 $\lambda_{gtw}$，补偿单价为 $c_{bt},\nu_b$。每个 $g,w$ 最小化

$$\sum_{b\text{ registered with }g}\sum_t[(c_{bt}-\lambda_{gtw})C_t+\nu_b U],\quad 0\le C_t,S_t\le\Phi_b d_{bt},\quad \sum_t S_t\le\sum_t C_t\le\Lambda_b\sum_t d_{bt},\quad U=\sum_t(C_t-S_t).$$

运营商可选择并列最优响应。配电网提供全部充电功率。设节点充电总功率为 $H_{bt}$，电容器无功注入为 $Q^{\rm CAP}_{bt}$。节点 $b$ 在情景 $w$ 下的光伏额定出力为 $\bar G_{bw}$。给定分时光伏可用率 $\eta_{bwt}$ 时，时段 $t$ 的光伏出力满足 $0\le G_{bwt}\le\eta_{bwt}\bar G_{bw}$，可用率为零时出力也为零。仅给定额定出力时，各时段均取 $\eta_{bwt}=1$。各情景各时段的节点净需求及径向支路潮流满足

$$\begin{aligned}p_{bwt}&=d_{bt}+\sum_g(S_{gbwt}-C_{gbwt})-G_{bwt}+H_{bt},\quad q_{bwt}=D^Q_{bt}-Q^{\rm CAP}_{bt},\\P_{b+1}&=P_b-r_b I_b-p_b,\quad Q_{b+1}=Q_b-x_b I_b-q_b,\\ V_{b+1}&=V_b-2(r_bP_b+x_bQ_b)-(r_b^2+x_b^2)I_b,\quad V_bI_b\ge P_b^2+Q_b^2.\end{aligned}$$

$r_b,x_b$ 为电阻和电抗，$V_b,I_b$ 为电压和电流幅值平方。末端潮流等于末端净需求。给定市场价 $m_{tw}$ 和情景概率 $\rho_w$，最小化期望购电及激励支出

$$\sum_{w,b,t}\rho_w\left(m_{tw}p_{bwt}+\sum_g\lambda_{gtw}C_{gbwt}\right).$$

在充电窗口放宽的情形下，窗口外允许非负充电功率，连接功率上限仅在窗口内生效。电压限制分别考虑硬上下限和对低于下限的电压平方差额按给定系数计罚的情形。

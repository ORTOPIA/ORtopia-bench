# 信号路口公交车行驶速度规划

公交车在时刻 $t_0=k\Delta t$ 测得车速和位置 $X_0=(v_0,x_0)^\top$，需规划至下一站的期望车速。

取 $\Delta t=2$ 秒，$N=\max\{5,(t_{\rm ETA}-t_0)/\Delta t\}$ 须为整数。对 $i=1,\ldots,N$，给定时刻 $t_i=t_0+i\Delta t$ 的时刻表位置 $r_i$。期望车速 $u_i\in\mathbb R$ 在步初指定，只执行首个指令。驾驶员响应时间 $1.25\le\tau\le2.5$ 秒，状态和跟踪误差满足

$$v_i=v_{i-1}+\frac{\Delta t}{\tau}(u_i-v_{i-1}),\quad x_i=x_{i-1}+\Delta t\, v_{i-1},\quad z_i=r_i-x_i.$$

仅第一步指令满足 $0\le u_1\le\min(v_{\rm btl}(k),v_{\rm lim})$。终点满足 $|z_N|<\varepsilon$、$v_N=0$，其中 $\varepsilon>0$。各路口的配时固定。按每步给定概率水平，各路口给出保留的拥堵和消散开区间或相应车数筛选及组合规则。对每盏灯、每一步和所有保留区间，$x_i\in\hat R_J$ 时 $v_i=0$，$x_i\in\hat R_C$ 时 $v_i$ 等于该灯的饱和消散临界车速 $v_C$。重叠区间内所有要求同时成立。

交通流入独立，入口为自由流，无排队溢出，公交车对三角形流量密度图影响可忽略。每盏灯给出停车线 $L$、周期 $T>0$ 和红灯偏移 $t_1^r,t_2^r$。相对该灯时间原点，$c=\lfloor t/T\rfloor$，$A_c=t_1^r+cT$，$B_c=t_2^r+cT$。各恒流情景给出车数 $n_a$ 和概率 $p_a>0$，$\sum_a p_a=1$。设 $q=n_a/T$，$0<q<Q_C=v_f\rho_C$，$v_f>0$，$0<\rho_C<\rho_J$，$\rho_A=q/v_f$。排队、消散、离去和压力波速分别为

$$W_1=-q/(\rho_J-\rho_A),\qquad W_2=W_4=-Q_C/(\rho_J-\rho_C),\qquad W_3=(Q_C-q)/(\rho_C-\rho_A).$$

每盏灯和每种情景在早于各采样周期的周期 $c_0$ 给定初始残余点 $(b,h)$，$b\le A_{c_0}$，$h\le L$。后续每周期的交点 $(s,g)$ 和新残余点 $(b',h')$ 满足下式，分母非零。

$$s=\frac{-W_1 b+W_2 B_c+h-L}{W_2-W_1},\quad g=h+W_1(s-b),\quad b'=\min\left(A_c,\frac{-W_3s+W_4A_c+g-L}{W_4-W_3}\right),\quad h'=\min(L,g+W_3(b'-s)).$$

在 $t=t_i$，令 $D=L+W_2(t-B_c)$，$P=L+W_4(t-A_c)$，$P^\prime=L+W_4(t-A_c-T)$，$S=g+W_3(t-s)$，$E=h+W_1(t-b)$。相应的拥堵区和消散区为

$$R_J=(\max(D,P^\prime),\min(L,S)),\qquad R_C=(\max(P,E),\min(L,D)).$$

设 $z(u)$ 为跟踪误差向量，$Q,R$ 为给定正定对角矩阵。选择整串指令以最小化

$$\tfrac12\big[z(u)^\top Qz(u)+u^\top Ru-z(0)^\top Qz(0)\big].$$

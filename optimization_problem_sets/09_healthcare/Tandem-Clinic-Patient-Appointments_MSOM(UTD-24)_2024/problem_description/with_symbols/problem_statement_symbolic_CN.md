# 多站点门诊预约安排

医院为按既定顺序到诊的 $K$ 位患者安排经过 $N$ 个站点的预约表 $a_k^n$。每站只有一名医护人员，所有患者均按时到诊，按同一顺序逐站接受不间断的服务。给定非空有限等权情景集 $\Omega$，情景 $\omega$ 下的服务时长为 $d_{kn}^\omega\ge0$。同一预约表适用于全部情景。各站正常下班时刻为 $T_n\ge0$。

预约为连续时间，首位患者首站预约为零。每站的预约随患者顺序不减，每位患者的预约随站点顺序不减。双方均就绪时立即开始服务，末位患者完工且正常工时已结束时下班。下列关系唯一确定每个情景的实际时刻。

各项单价均非负，按患者给出普通等待和休闲等待单价，按站点给出普通空闲、可利用空闲和加班单价。休闲等待及可利用空闲的单价分别不超过对应普通单价。请选择预约表，使五项费用的情景平均值最低。

$$
\begin{gathered}
a_1^1=0,\qquad 0\le a_k^n\le T_n,\qquad
a_k^n\le a_{k+1}^n,\qquad a_k^n\le a_k^{n+1}.
\end{gathered}
$$

相邻次序约束只用于存在下一位患者或下一站的下标。下式省略情景上标。$R,A,S,C,F$ 依次表示患者就绪、医护可接诊、开始、完工和实际下班时刻。
$$
\begin{aligned}
P_{kn}&=\begin{cases}a_k^n& n=1,\\ C_{k,n-1}& n>1,\end{cases}
& V_{kn}&=\begin{cases}a_k^n& k=1,\\ C_{k-1,n}& k>1,\end{cases}\\
R_{kn}&=\max(a_k^n,P_{kn}), & A_{kn}&=\max(a_k^n,V_{kn}),\\
S_{kn}&=\max(R_{kn},A_{kn}), & C_{kn}&=S_{kn}+d_{kn}^\omega,\\
F_n&=\max(T_n,C_{Kn}). &&
\end{aligned}
$$

普通等待、休闲等待、普通空闲、可利用空闲与加班的单位费用满足 $0\le\ell_k\le w_k$、$0\le u_n\le i_n$、$o_n\ge0$。
$$
\begin{aligned}
J_\omega={}&\sum_{k,n}\big[w_k(S_{kn}-R_{kn})+\ell_k(R_{kn}-P_{kn})\big]\\
&+\sum_{k,n}\big[i_n(S_{kn}-A_{kn})+u_n(A_{kn}-V_{kn})\big]\\
&+\sum_n o_n(F_n-T_n),\\
&\min_{a}\ \frac{1}{|\Omega|}\sum_{\omega\in\Omega}J_\omega .
\end{aligned}
$$

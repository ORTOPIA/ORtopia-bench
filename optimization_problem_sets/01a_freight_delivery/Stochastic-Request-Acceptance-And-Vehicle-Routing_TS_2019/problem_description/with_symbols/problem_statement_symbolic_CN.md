# 单车服务请求接受、路径选择与等待决策问题

一辆车在时长为 $T$ 的工作日内为区域 $\mathcal C$ 中的客户提供服务。场站记为 $o$，位置间的行驶时间 $d(\cdot,\cdot)$ 和每次原地等待的时长 $\bar t$ 已知。提前提出请求的客户集合为 $\mathcal C_{\rm early}\subseteq\mathcal C$。这些客户必须全部得到服务，并且存在一条从场站出发、服务这些客户后在工作日内返回场站的路线。工作日内还会随机出现新的服务请求，其到达时间和位置服从给定的联合分布。

决策时点为 $k=0,\ldots,K$，终止时点 $K$ 可以是随机的。状态 $s_k=(c_k,t_k,\bar{\mathcal C}_k,\tilde{\mathcal C}_k)$ 依次记录当前位置、当前时间、已分配但尚未服务的客户集合和新观察到的请求集合，其中 $c_k\in\mathcal C$，$0\le t_k\le T$。初始和终止状态满足

$$s_0=(o,0,\mathcal C_{\rm early},\varnothing),\qquad s_K=(o,t_K,\varnothing,\varnothing).$$

运营者从全部确定性马尔可夫策略组成的集合 $\Pi$ 中选择策略 $\pi$。在每个决策时点，策略根据当前状态选择可行动作 $x=X_k^\pi(s_k)=(a,c)$。向量 $a\in\{0,1\}^{|\tilde{\mathcal C}_k|}$ 的每个分量对应一个新请求，取一表示接受，取零表示拒绝。决定不可撤销，接受请求即承担服务义务。记本次新接受的客户集合为 $\tilde{\mathcal C}'_k$，则决策后状态为

$$s_k^x=(c_k,t_k,\bar{\mathcal C}_k^x),\qquad \bar{\mathcal C}_k^x=\bar{\mathcal C}_k\cup\tilde{\mathcal C}'_k.$$

目的地 $c$ 须满足

$$c\in\bar{\mathcal C}_k\cup\tilde{\mathcal C}'_k\cup\{c_k,o\},\qquad \bar{\mathcal C}_k\cup\tilde{\mathcal C}'_k\setminus\{c_k\}\ne\varnothing\ \Longrightarrow\ c\ne o.$$

选择 $c=c_k$ 表示原地等待。必须存在一条从 $c_k$ 出发、经过全部已分配客户并返回场站的路线，行驶时间不得超过 $T-t_k-\bar t\,\mathbf1_{\{c=c_k\}}$。

对于 $k<K$，若 $c\ne c_k$，下一次决策在到达目的地时进行，服务完成记在出发位置。此时

$$c_{k+1}=c,\qquad t_{k+1}=t_k+d(c_k,c),\qquad \bar{\mathcal C}_{k+1}=\bar{\mathcal C}_k^x\setminus\{c_k\}.$$

若 $c=c_k$，下一次决策在等待结束后于原地进行，且本次决策前后的待服务客户集合须相同，即

$$c_{k+1}=c_k,\qquad t_{k+1}=t_k+\bar t,\qquad \bar{\mathcal C}_k=\bar{\mathcal C}_k^x.$$

当 $0<k<K$ 时，$\tilde{\mathcal C}_k$ 为在 $(t_{k-1},t_k]$ 内到达的请求集合。每次决策的收益 $R(s_k,x)=|\tilde{\mathcal C}'_k|$ 为本次新接受的当日请求数。给定初始状态，运营者的目标为

$$\max_{\pi\in\Pi}\ \mathbb E\!\left[\left.\sum_{k=0}^K R\bigl(s_k,X_k^\pi(s_k)\bigr)\right|s_0\right].$$

# P0523　现金调拨

实例 `P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2`　|　逐项最优解

## 求解方法

主动约束分支、嵌套连续根存在性与有向舍入区间核验

1. 仅用原文 μ≠0 分支，逐行从冻结输入重算正方差。设 t=2μ/σ²，b=h/μ，r=S−Q，z=Q−q，E=1−exp(−tr)，a=(br+λ)/E，p=k+ℓ+τ。代入原文(78)至(80)后为 a(r−E/t)−br²/2+τd=L，a(exp(tz)−1)−bz−p=η，a[exp(tz)(exp(tq)−1)/t−q]−bq(z+q/2)−pq=K。第三式只消去了由互补条件保证为0的 η(u−q)。
2. S<M 时取 λ=0。若 r=d，从首式计算并严格核对 τ>0。否则取 τ=0 对 r 验证异号括区。再按 q=u 与 q<u 分支。前者由第三式对 z 验证异号，代回第二式确认 η>0。后者令 η=0，先用第二式包围 z，再用第三式包围 q。严格验证全部未激活上限及正性。
3. S=M 的82项均有 q=u、r<d，令 τ=0，z=M−r−u。从首式得 a=(L+br²/2)/(r−E/t)，代入第三式对 r 验证异号，另核 λ=aE−br>0 及 η>0。分母区间均排除0。
4. 订立区间时按 candidate.decisions.bands[i] 的 q、Q、S、cost 顺序读取。取等上限精确固定。求根量 r、z、q 各以该行对应值为中心，半径分别 10⁻⁴³、10⁻³⁵、10⁻²⁷。所有先前变量均保留整段区间后再核对后续端点符号。S=M 时 z 由等式直接确定。连续函数的异号保障逐层存在根。按原模型第7节的唯一非负解刻画，该根是全局最优控制带。验证算法独立于求解算法，对十进制运算及正确舍入指数函数逐步外扩一格。
5. 再用原式(39)同时包围准确根成本和可行小数点成本，逐行下界为 bands[i][3]−10⁻⁹，上界为 bands[i][3]+10⁻⁹。区间仅针对各行原目标，未联立或加总。tests.max_point_loss_bound 是已提交小数点与最优根成本差的逐行上界最大值。

## 结果

各分量保存在结果文件的 benchmark.value 中。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0523 real "P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Constrained-Average-Cost-Brownian-Inventory_OR(UTD-24)_2008/solutions/real/P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `2c65b743e10da88c16e03409d712c4d4d11e8e2a8f263864a52134b2e4ef9728`。

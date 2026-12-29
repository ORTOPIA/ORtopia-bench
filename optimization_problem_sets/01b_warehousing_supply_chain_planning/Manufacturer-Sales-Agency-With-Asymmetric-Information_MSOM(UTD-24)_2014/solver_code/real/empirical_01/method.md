# P0474　固定批发价格下的销售代理合同菜单设计问题

实例 `empirical_01`　|　最优解

## 求解方法

包络恢复工资，逐信号严格凹二次上界可达。以区间算术和解析Taylor余项复核目标。

1. 佣金非负且每一型参与，令信号趋于负无穷得L≥0。取L=0时所有型仍满足参与，最优工资由(A.3)给出。
2. 记z为标准化信号，g=w−c，a=A/k，R=(1−Φ)/φ。标准化后目标每一点关于佣金为严格凹二次式，全域最大者是max(0,g−aR)。R=∫₀^∞exp(−zu−u²/2)du严格下降，佣金单调不减，因此该逐点上界可由一份菜单同时达到。
3. 最优增量为从唯一阈值起积分 kφ(g−aR)²/2。80位区间核阈值符号，阈值至10以160个区间作11阶Taylor积分，超过10用φ(10)/10界尾质量。
4. 在z≥−1上，|R^(j)|≤∫₀^∞u^j exp(u−u²/2)du，由分部积分上界T₀=5、T₁=6、T_{j+1}=T_j+jT_{j−1}。φ各导数用正态傅里叶表示的绝对矩上界，R₀=R₁=1，R_{j+1}=jR_{j−1}。卷积第12阶系数界给对称积分余项。Φ的交错幂级数余项按第一个略项求界。

## 结果

目标值为 8.458995472923823。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0474 real "empirical_01" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Manufacturer-Sales-Agency-With-Asymmetric-Information_MSOM(UTD-24)_2014/solutions/real/empirical_01/optimal_solution.json"
```

输入文件 SHA-256 为 `2aab407a98127e7fbca249b61772c642529aed5956d51e349fae156f960cfe7e`。

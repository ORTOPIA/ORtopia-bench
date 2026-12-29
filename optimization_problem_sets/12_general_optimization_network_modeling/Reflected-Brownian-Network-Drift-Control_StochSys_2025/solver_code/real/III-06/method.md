# P0530　拥堵队列的动态输入控制

实例 `III-06`　|　最优解

## 求解方法

构造连续二阶值函数并验证整个状态空间的折现HJB不等式。

1. 设g=√(2r/A)、k=2r/(√(b²+2Ar)+b)、H=h/r，r为折现率，c为单位控制费。当前H>c，阈值s由cosh(gs)+(k/g)sinh(gs)=H/(H−c)唯一给出。
2. 取导数v′在z≤s时为H−(H−c)[cosh(g(s−z))+(k/g)sinh(g(s−z))]，在z≥s时为H−(H−c)exp(−k(z−s))。导数和二阶导数在s连接，v′(0)=0，且v′严格递增并在s等于c。
3. 令v(0)=Av″(0)/(2r)。代入得Av″/2+hz−rv+min_{0≤θ≤b}θ(c−v′)=0。低于s取0，高于s取b，切换点两者同值。
4. 折现Itô公式在0的反射项为0。漂移有界，反射状态期望至多线性增长，v亦为至多线性，所以折现终端项趋零，任意控制的成本至少v(0)，阈值反馈取等。

## 结果

目标值为 23.49740928610321。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0530 real "III-06" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Reflected-Brownian-Network-Drift-Control_StochSys_2025/solutions/real/III-06/optimal_solution.json"
```

输入文件 SHA-256 为 `a394ebc94e6026db9574453a9c7ecc98a328d409dbf1f2d6bc97ea7246d98eee`。

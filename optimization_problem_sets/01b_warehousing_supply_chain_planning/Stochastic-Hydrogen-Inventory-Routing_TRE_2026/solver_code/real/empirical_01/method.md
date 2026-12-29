# P0501　随机供需下的氢气库存、外售和配送决策

实例 `empirical_01`　|　最优解

## 求解方法

有理数平均成本最优性方程、整顶点分片延拓与望远镜求和

1. 单位取20公斤，日初库存 A,B 和决策后库存 u,v。发货 v-B，外售 A+B-u-v，约束为 0≤v-B≤6，u+v≤A+B 及各自库存界。分开有车和无车两个闭域，有车且零发货被无车严格支配。每个格点枚举全部不同的非支配整数格动作。
2. 把 H(A,B) 在 A,B,A+B 的相邻整数平面切成的三角形上插值。按 u,v,u+v 同样剖分，任一供需冲击均为整数，截断到货或缺货后，下一状态在单个闭三角形或边上，故 H 的条件期望及即期成本分片仿射。各片同时包含当前状态和决策变量。
3. 每片的约束法向量（忽略正负）为 A,B,A+B,u,v,u+v,v-B,A+B-u-v，右端均为整数。全部70个四阶行列式逐个精确计算，非零值绝对值为1，故每个顶点为整数。四维有界多面体上仿射 Bellman 剩余的最小值必在顶点取得。零发货带车顶点仅多加正运费，所证下界也成立。
4. 精确检验全部格点动作的 c+E[H(next)]-H(current)-g≥0。H 有界，沿原域任意策略望远镜求和，平均成本下极限≥g。所给格点决策逐一达等号，原始初始库存和所有冲击都在该格上，策略闭合且达到 g。离开格点时可取不发货、不外售，指定初态不会访问。

## 结果

目标值为 10.086569787822954。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0501 real "empirical_01" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Stochastic-Hydrogen-Inventory-Routing_TRE_2026/solutions/real/empirical_01/optimal_solution.json"
```

输入文件 SHA-256 为 `4603c7b95d50023a7f31651b2dff5009c5889405f1d2ef4cf4bd62f6690ed8f9`。

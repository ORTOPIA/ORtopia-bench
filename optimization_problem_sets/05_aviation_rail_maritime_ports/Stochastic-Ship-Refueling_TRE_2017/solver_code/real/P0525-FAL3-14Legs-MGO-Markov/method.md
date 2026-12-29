# P0525　班轮逐港补油

实例 `P0525-FAL3-14Legs-MGO-Markov`　|　最优解

## 求解方法

给定离散价格转移与五档耗油下的凸分段线性成本递推，整数断点采用有理数运算。

## 结果

目标值为 11146804.100792151。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0525 real "P0525-FAL3-14Legs-MGO-Markov" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Stochastic-Ship-Refueling_TRE_2017/solutions/real/P0525-FAL3-14Legs-MGO-Markov/optimal_solution.json"
```

输入文件 SHA-256 为 `bc2357c399e2ae0da80cb6fa3219cbaccf8f83da539a9739032295f1baf27559`。

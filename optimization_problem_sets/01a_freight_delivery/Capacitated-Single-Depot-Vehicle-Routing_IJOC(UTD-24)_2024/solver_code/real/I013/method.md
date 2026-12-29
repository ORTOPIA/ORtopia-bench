# P0122　有限车队下的仓库配送路线安排

实例 `I013`　|　最优解

## 求解方法

按车辆还原从仓库出发的路线，核算每条线路的访问和装载。将需求覆盖和有限车队数量同时纳入路线选择，按实际选用的线路汇总费用。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 99725.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0122 real "I013" --strict --solution "optimization_problem_sets/01a_freight_delivery/Capacitated-Single-Depot-Vehicle-Routing_IJOC(UTD-24)_2024/solutions/real/I013/optimal_solution.json"
```

输入文件 SHA-256 为 `fca0619e5b38961c0717baad1510555f925b8cb1033e550eceb8ed231e2f5c94`。

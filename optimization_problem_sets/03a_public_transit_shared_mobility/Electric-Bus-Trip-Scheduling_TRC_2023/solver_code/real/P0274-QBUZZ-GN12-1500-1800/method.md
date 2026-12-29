# P0274　电动公交的时空运行与电量安排

实例 `P0274-QBUZZ-GN12-1500-1800`　|　最优解

## 求解方法

沿公交时空路径重建行驶、等待和充电事件。逐事件校验电量与车辆可达性并核算成本，按同版独立最优性证据比较。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 2019.29268。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0274 real "P0274-QBUZZ-GN12-1500-1800" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Trip-Scheduling_TRC_2023/solutions/real/P0274-QBUZZ-GN12-1500-1800/optimal_solution.json"
```

输入文件 SHA-256 为 `759598da2aeb923a882e5460b3db73537146ce8905a4454d4212500d5238aaa9`。

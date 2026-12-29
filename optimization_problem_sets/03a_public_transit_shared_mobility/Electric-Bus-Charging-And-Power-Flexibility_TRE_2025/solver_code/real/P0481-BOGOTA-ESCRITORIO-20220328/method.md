# P0481　电动公交车队的两阶段排班与充电调度

实例 `P0481-BOGOTA-ESCRITORIO-20220328`　|　最优解

## 求解方法

第一阶段安排电动公交车辆和任务接续，第二阶段按运营条件安排充电。复核第一阶段可行上界与全局下界同为 395。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 395.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0481 real "P0481-BOGOTA-ESCRITORIO-20220328" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Charging-And-Power-Flexibility_TRE_2025/solutions/real/P0481-BOGOTA-ESCRITORIO-20220328/optimal_solution.json"
```

输入文件 SHA-256 为 `db1e8fa48d13f3d966db38f8d408bb13cc3a0adfd0d084ac71e40c823ca180d9`。

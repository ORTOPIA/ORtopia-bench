# P0154　市郊铁路与地铁的列车时刻和速度安排

实例 `P0154-Beijing-Batong-Line1-westbound-operator-2018`　|　最优解

## 求解方法

两类列车在共用固定闭塞区间 BT-run-03 的入段偏移完全相同。任意相邻车的起发差至少为该段 155 秒加安全间隔 18 秒。首发非负，累加起发下界再加各类固定全程时长。原可行调速轨迹和后继顺序达到该下界。

## 结果

目标值为 102710.0。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。

```sh
python "optimization_problem_sets/04_urban_rail_transit/Commuter-Metro-Train-Scheduling_TRC_2023/solver_code/real/P0154-Beijing-Batong-Line1-westbound-operator-2018/optimize_real.py" "optimization_problem_sets/04_urban_rail_transit/Commuter-Metro-Train-Scheduling_TRC_2023/data_instances/real/P0154-Beijing-Batong-Line1-westbound-operator-2018/instance.json" P0154-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0154 real "P0154-Beijing-Batong-Line1-westbound-operator-2018" --strict --solution "optimization_problem_sets/04_urban_rail_transit/Commuter-Metro-Train-Scheduling_TRC_2023/solutions/real/P0154-Beijing-Batong-Line1-westbound-operator-2018/optimal_solution.json"
```

输入文件 SHA-256 为 `d3b5bd807d205934c0deee1b710579502b387207a0c1ea47d6cd212c27bed401`。

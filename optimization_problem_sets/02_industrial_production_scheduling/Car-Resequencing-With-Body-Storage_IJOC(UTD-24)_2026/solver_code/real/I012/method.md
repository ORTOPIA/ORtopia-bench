# P0020　涂装车身存储中的生产排序、车道分配与总装衔接

实例 `I012`　|　最优解

## 求解方法

两种车身至少一次切换。三种颜色各有16、9、25辆，连续同色上限15，至少五段。配置数量三维递推在每个前缀累计十项偏差，给出不依赖缓存的下界。按原配额构造上游和六条FIFO车道，全部约束由原程序复验。

## 结果

目标值为 409992.5。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。

```sh
python "optimization_problem_sets/02_industrial_production_scheduling/Car-Resequencing-With-Body-Storage_IJOC(UTD-24)_2026/solver_code/real/I012/optimize_real.py" "optimization_problem_sets/02_industrial_production_scheduling/Car-Resequencing-With-Body-Storage_IJOC(UTD-24)_2026/data_instances/real/I012/instance.json" P0020-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0020 real "I012" --strict --solution "optimization_problem_sets/02_industrial_production_scheduling/Car-Resequencing-With-Body-Storage_IJOC(UTD-24)_2026/solutions/real/I012/optimal_solution.json"
```

输入文件 SHA-256 为 `92e8d9aa183c9238bc29b17b58ed55456e5b8dc03fcc1219c99f73c1e0aadfeb`。

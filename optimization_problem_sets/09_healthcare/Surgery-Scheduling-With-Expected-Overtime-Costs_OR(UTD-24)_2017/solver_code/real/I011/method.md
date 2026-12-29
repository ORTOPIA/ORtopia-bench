# P0181　手术、麻醉师与手术室联合排程

实例 `I011`　|　最优解

## 求解方法

联合给手术分配麻醉师、手术室与开始时刻。按时间排序核对两类资源的互斥区间，并按原费用项计算联合排程成本。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 2984.9444444444443。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0181 real "I011" --strict --solution "optimization_problem_sets/09_healthcare/Surgery-Scheduling-With-Expected-Overtime-Costs_OR(UTD-24)_2017/solutions/real/I011/optimal_solution.json"
```

输入文件 SHA-256 为 `32fce641219b9817a44381480619ff3d6a71d4426eb7a07f0653c38fff08886c`。

# P0075　多资源协同作业排程

实例 `I016`　|　最优解

## 求解方法

按作业的前置关系确定开始与完工时间。对每种共享资源合并相交的占用区间，检查每一时刻的总量，再核对排程目标和已闭合的存档界。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 1487100.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0075 real "I016" --strict --solution "optimization_problem_sets/02_industrial_production_scheduling/Multiresource-Job-Shop-Scheduling_POM(UTD-24)_2023/solutions/real/I016/optimal_solution.json"
```

输入文件 SHA-256 为 `8825546c4f3ddc793ca0807eaaa3b9f826d3d49c883a9661fc3bc182390e3704`。

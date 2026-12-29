# P0310　按区域紧急程度分配救灾物资

实例 `P0310-Tainan-shelter-stock-allocation`　|　最优解

## 求解方法

按区域紧急程度构造原分配线性规划。以有理数分别核对资源可行性、对偶价格及两边目标，利用强对偶确认最优。

## 结果

目标值为 0.008183198349870356。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0310 real "P0310-Tainan-shelter-stock-allocation" --strict --solution "optimization_problem_sets/10_emergency_response/Urgent-Relief-Supply-Allocation_TRE_2007/solutions/real/P0310-Tainan-shelter-stock-allocation/optimal_solution.json"
```

输入文件 SHA-256 为 `f82137bfbfb2cbe94657209debcc2ce7b4baf0b7a000664e94e4593de8c478af`。

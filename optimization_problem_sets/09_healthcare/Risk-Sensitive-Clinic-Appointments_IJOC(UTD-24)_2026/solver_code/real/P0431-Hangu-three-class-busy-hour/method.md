# P0431　预约排序与延迟风险控制

实例 `P0431-Hangu-three-class-busy-hour`　|　最优解

## 求解方法

all type permutations, earliest feasible integer appointments

## 结果

目标值为 760.9047619047619。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0431 real "P0431-Hangu-three-class-busy-hour" --strict --solution "optimization_problem_sets/09_healthcare/Risk-Sensitive-Clinic-Appointments_IJOC(UTD-24)_2026/solutions/real/P0431-Hangu-three-class-busy-hour/optimal_solution.json"
```

输入文件 SHA-256 为 `6aeb231db1ab0f2cb9eea525329e90c74c0c8cfec5203ca8de49ce03d126456f`。

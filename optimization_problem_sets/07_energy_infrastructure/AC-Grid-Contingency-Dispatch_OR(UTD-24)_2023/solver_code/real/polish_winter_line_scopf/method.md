# P0438　考虑事故后机组与电压响应的预防性交流调度

实例 `polish_winter_line_scopf`　|　参考解

## 求解方法

沿用本题极坐标修正式。固定基态后逐项重算 3,081 个故障下的相角、调频、母线修正及罚项，按模型规定的权重汇总。

## 结果

目标值为 581259.3140442092。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0438 real "polish_winter_line_scopf" --strict --solution "optimization_problem_sets/07_energy_infrastructure/AC-Grid-Contingency-Dispatch_OR(UTD-24)_2023/solutions/real/polish_winter_line_scopf/reference_solution.json"
```

输入文件 SHA-256 为 `145b1a4ea757362185373ee5277cb8f2bd68bace49824654c58d4043173c6bd2`。

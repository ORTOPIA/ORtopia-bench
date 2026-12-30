# P0439　含线路与变压器的正常及事故工况联合交流调度

实例 `polish_offpeak_regional_scacopf`　|　上下界

## 求解方法

重放基态和 3,689 个故障下的相角、电压及有功响应。check_lower.py 用孤岛贡献、网络环路与对偶乘子独立复算下界，按相同权重比较可行成本。

## 结果

下界约为 1383188.193405，上界约为 1396627.91。相对界宽约为 0.963624%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0439 real "polish_offpeak_regional_scacopf" --strict --solution "optimization_problem_sets/07_energy_infrastructure/AC-Grid-Regional-Contingency-Response_OR(UTD-24)_2023/solutions/real/polish_offpeak_regional_scacopf/bounds.json"
```

输入文件 SHA-256 为 `eb4b86b5224d817b8919c2b1475f570c9046417a3baaa87f57d58751e951de7a`。

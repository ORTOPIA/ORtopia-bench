# P0168　根据已知需求历史调节出力的机组安排

实例 `P0168-October-Firm-Repower`　|　最优解

## 求解方法

对每条历史轨迹单独优化得到允许预知未来的成本下界。复核只读取当前及过去需求的共同出力规则，所得成本与下界相同。

## 结果

目标值为 860.9104666666667。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0168 real "P0168-October-Firm-Repower" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Adaptive-Unit-Commitment-Under-Uncertain-Demand_OR(UTD-24)_2016/solutions/real/P0168-October-Firm-Repower/optimal_solution.json"
```

输入文件 SHA-256 为 `1138a6e364b640100bae3ed8e877d75135dd6637b4dd07d3b93351b5f4edcf27`。

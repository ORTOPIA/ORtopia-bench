# P0099　从有无特征中选择简短分类规则

实例 `I016`　|　最优解

## 求解方法

按同一特征模式的两类计数合并。枚举所有非空可命中子句，按命中收益的符号加入 OR 的必要单边约束。原式允许重复子句，补到固定个数后逐模式复算。

## 结果

目标值为 18151349.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0099 real "I016" --strict --solution "optimization_problem_sets/11_information_quantum_technology/Interpretable-Binary-Classification-Rule-Selection_IJOC(UTD-24)_2024/solutions/real/I016/optimal_solution.json"
```

输入文件 SHA-256 为 `f1234a0206f95c95495f451f88e83c8699ce69ebd5c4da85b816eb3a080b4ced`。

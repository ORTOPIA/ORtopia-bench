# P0541　隐状态下的风险敏感成本控制

实例 `IV-08`　|　最优解

## 求解方法

分别递推两个隐状态下的第一、第二矩，按模型给定的风险敏感目标比较各动作。核对反馈策略对全部可达状态的选择。

## 结果

目标值为 14149180.123436993。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0541 real "IV-08" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Risk-Sensitive-Partially-Observable-Control_MOR_2017/solutions/real/IV-08/optimal_solution.json"
```

输入文件 SHA-256 为 `606b312368e09dbd00697a19ce8527d3517425972e22642089a94a46b0c03e21`。

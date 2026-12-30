# P0456　利润分成

实例 `P0456-real-contract-network-v2`　|　逐项最优解

## 求解方法

严格单峰性由逐段导数区间证明，再验证唯一内点根的括区、可行性与逐行价值上下界。

## 结果

共 11549 项，每项的结果顺序与实例输入一致。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0456 real "P0456-real-contract-network-v2" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Distributionally-Robust-Supply-Chain-Profit-Sharing_OR(UTD-24)_2018/solutions/real/P0456-real-contract-network-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `c2494f70297de3b2038254ea3573329575a511e63e01125e545288cd4214764c`。

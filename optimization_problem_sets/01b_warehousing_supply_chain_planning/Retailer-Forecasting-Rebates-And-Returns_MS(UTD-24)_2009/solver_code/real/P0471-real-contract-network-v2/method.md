# P0471　返利与预测菜单

实例 `P0471-real-contract-network-v2`　|　逐项最优解

## 求解方法

逐行计算信号条件下的预测收益，核对返利菜单和费用。将各行实现的收益同对应上界比较，保留逐行结果。

## 结果

共 3603 项，每项的结果顺序与实例输入一致。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0471 real "P0471-real-contract-network-v2" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Retailer-Forecasting-Rebates-And-Returns_MS(UTD-24)_2009/solutions/real/P0471-real-contract-network-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `e0297bd141d4d0a199c4863c43d4e7e55ac45e28076e3009975e0b5f722563a6`。

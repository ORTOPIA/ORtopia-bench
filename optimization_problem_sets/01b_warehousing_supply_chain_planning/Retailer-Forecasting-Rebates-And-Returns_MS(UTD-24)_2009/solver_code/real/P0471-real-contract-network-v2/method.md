# P0471　返利与预测菜单

实例 `P0471-real-contract-network-v2`　|　逐项最优解

## 求解方法

逐行计算信号条件下的预测收益，核对返利菜单和费用。将各行实现的收益同对应上界比较，保留逐行结果。

## 结果

各分量保存在结果文件的 benchmark.value 中。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0471 real "P0471-real-contract-network-v2" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Retailer-Forecasting-Rebates-And-Returns_MS(UTD-24)_2009/solutions/real/P0471-real-contract-network-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `4e2afab0b3d6147ee83620a2878acd866f4befef490a68656911b7fb73580a3f`。

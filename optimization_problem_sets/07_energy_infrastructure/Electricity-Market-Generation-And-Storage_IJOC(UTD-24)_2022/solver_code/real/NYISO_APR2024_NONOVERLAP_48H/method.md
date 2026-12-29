# P0013　双结算电力市场中的发电与储能售电安排

实例 `NYISO_APR2024_NONOVERLAP_48H`　|　最优解

## 求解方法

在情景树上对机组启停作整数决策，沿树枝连接出力和储能状态。分段插值燃料成本，按情景概率汇总双结算收入与运行成本，由求解器闭合全局界。

## 结果

目标值为 119612.45899888578。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0013 real "NYISO_APR2024_NONOVERLAP_48H" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Electricity-Market-Generation-And-Storage_IJOC(UTD-24)_2022/solutions/real/NYISO_APR2024_NONOVERLAP_48H/optimal_solution.json"
```

输入文件 SHA-256 为 `804932e16bc98a2ae044bcc520b0f9b56d8c3168111822fc8e81e23bfc3767c9`。

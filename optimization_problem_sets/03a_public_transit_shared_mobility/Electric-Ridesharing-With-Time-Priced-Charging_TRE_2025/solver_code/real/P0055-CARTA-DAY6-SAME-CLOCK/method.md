# P0055　分时充电的电动共享乘车服务

实例 `P0055-CARTA-DAY6-SAME-CLOCK`　|　最优解

## 求解方法

从原始登记约束直接读取全部变量、上下界和仿射行，按原分时电费、里程和超额乘车时间求解并重放。

## 结果

目标值为 355.1761391742453。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0055 real "P0055-CARTA-DAY6-SAME-CLOCK" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Ridesharing-With-Time-Priced-Charging_TRE_2025/solutions/real/P0055-CARTA-DAY6-SAME-CLOCK/optimal_solution.json"
```

输入文件 SHA-256 为 `7fdc6293874ce23bcf8bf1289048b440fd1196f78651f7853a9d413b96ae867b`。

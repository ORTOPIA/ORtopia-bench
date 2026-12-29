# P0460　为零担货运选择每日运输路线

实例 `P0460-OHIO-CW-2013-PALLETS`　|　最优解

## 求解方法

逐批放松未来的共享容量，每批当日至多两托获得奖励，其余最早下一期到达。初始及后续批次的余量都不超过三托，且下一天必无新到达，可经中转站全数按时送达。无迟到或外包费用，逐批奖励上界同时取到。按五日循环求几何级数。

## 结果

目标值为 18.592404007756784。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。

```sh
python "optimization_problem_sets/01a_freight_delivery/Dynamic-Less-Than-Truckload-Freight-Dispatch_TS_2023/solver_code/real/P0460-OHIO-CW-2013-PALLETS/optimize_real.py" "optimization_problem_sets/01a_freight_delivery/Dynamic-Less-Than-Truckload-Freight-Dispatch_TS_2023/data_instances/real/P0460-OHIO-CW-2013-PALLETS/instance.json" P0460-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0460 real "P0460-OHIO-CW-2013-PALLETS" --strict --solution "optimization_problem_sets/01a_freight_delivery/Dynamic-Less-Than-Truckload-Freight-Dispatch_TS_2023/solutions/real/P0460-OHIO-CW-2013-PALLETS/optimal_solution.json"
```

输入文件 SHA-256 为 `5a218fb557f4a0b63be11e5ebfe37b7a4c626a6f39855f25caf317a1fbc9c355`。

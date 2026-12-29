# P0163　固定仓库与港口之间的电动货车运输和充电

实例 `P0163-MAHER-MONROE-20190719-BYD-IMPORT`　|　最优解

## 求解方法

空载去港、满载返库，枚举两个方向的全部简单路径。第一趟发车前不可充电。按总电量缺口向上取整得到必需充电期数，等待只增成本。至少四趟时仅司机工资已超过现有可行值。

## 结果

目标值为 66.6003。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。

```sh
python "optimization_problem_sets/01a_freight_delivery/Electric-Truck-Port-Drayage-And-Charging_TRC_2024/solver_code/real/P0163-MAHER-MONROE-20190719-BYD-IMPORT/optimize_real.py" "optimization_problem_sets/01a_freight_delivery/Electric-Truck-Port-Drayage-And-Charging_TRC_2024/data_instances/real/P0163-MAHER-MONROE-20190719-BYD-IMPORT/instance.json" P0163-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0163 real "P0163-MAHER-MONROE-20190719-BYD-IMPORT" --strict --solution "optimization_problem_sets/01a_freight_delivery/Electric-Truck-Port-Drayage-And-Charging_TRC_2024/solutions/real/P0163-MAHER-MONROE-20190719-BYD-IMPORT/optimal_solution.json"
```

输入文件 SHA-256 为 `fb1dbb563def5d42a272264527373bac7135d27513ddff5707fd2212b3ee3da4`。

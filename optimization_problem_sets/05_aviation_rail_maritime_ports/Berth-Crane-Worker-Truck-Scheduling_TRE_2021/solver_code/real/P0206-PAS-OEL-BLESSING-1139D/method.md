# P0206　泊位岸桥人员与集卡协同

实例 `P0206-PAS-OEL-BLESSING-1139D`　|　最优解

## 求解方法

按舱口还原逐时隙作业安排，检查岸桥、人员和集卡占用。将可行完工时隙与独立整数下界 19 比较。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 19.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0206 real "P0206-PAS-OEL-BLESSING-1139D" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Berth-Crane-Worker-Truck-Scheduling_TRE_2021/solutions/real/P0206-PAS-OEL-BLESSING-1139D/optimal_solution.json"
```

输入文件 SHA-256 为 `dd11f4953d14d5365ab7fa7070d7ca3118799ec6f2f4b9bb3794a763e0022d87`。

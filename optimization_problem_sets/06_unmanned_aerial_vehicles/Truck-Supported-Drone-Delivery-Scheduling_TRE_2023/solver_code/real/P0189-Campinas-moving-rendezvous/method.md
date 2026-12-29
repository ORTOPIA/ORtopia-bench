# P0189　多卡车与多无人机协同配送

实例 `P0189-Campinas-moving-rendezvous`　|　最优解

## 求解方法

枚举顾客在两组车机之间的划分。每组内部穷尽服务顺序及可行的起飞、回收安排，按原目标合并两组结果并比较全部划分。

## 结果

目标值为 6242.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0189 real "P0189-Campinas-moving-rendezvous" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Truck-Supported-Drone-Delivery-Scheduling_TRE_2023/solutions/real/P0189-Campinas-moving-rendezvous/optimal_solution.json"
```

输入文件 SHA-256 为 `1db856cb0c0c92480150dea860c9ddb378b96899be304a57e6e2ff35a05f2ae9`。

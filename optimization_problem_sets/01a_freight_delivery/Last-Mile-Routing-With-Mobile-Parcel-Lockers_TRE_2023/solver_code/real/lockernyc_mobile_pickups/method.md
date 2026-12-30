# P0494　移动包裹柜的行程、停靠点与服务时间

实例 `lockernyc_mobile_pickups`　|　参考解

## 求解方法

在给定任务链上逐段重算运营费用和时间，核对资源衔接与可行性。按完整决策范围记录候选方案的费用。

## 结果

目标值为 2300.4851391862953。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0494 real "lockernyc_mobile_pickups" --strict --solution "optimization_problem_sets/01a_freight_delivery/Last-Mile-Routing-With-Mobile-Parcel-Lockers_TRE_2023/solutions/real/lockernyc_mobile_pickups/reference_solution.json"
```

输入文件 SHA-256 为 `7ee60261d7d747020d2ec8f0f1c075343ebc11a5cfad95b0b0b0ce579fc16ef3`。

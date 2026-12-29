# P0494　移动包裹柜的行程、停靠点与服务时间

实例 `lockernyc_mobile_pickups`　|　上下界

## 求解方法

以整数任务价格向后递推任意时刻的最低剩余费用，逐分钟穷举给定化简成本阈值下的全部有效车辆序列。前缀按到达时间和成本支配。每次回库载量归零，任务只服务一次。阈值外方案由其余至多 13 条路径的最小化简费用补偿，与阈值内集合划分的全局界取较小者。距离单价向下取整到微单位，末任务超时超过路线差价及任务价格和阈值时可以删去。

## 结果

下界约为 843754279/500000，上界约为 1697.4475374732，相对界宽为 0.58552499%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0494 real "lockernyc_mobile_pickups" --strict --solution "optimization_problem_sets/01a_freight_delivery/Last-Mile-Routing-With-Mobile-Parcel-Lockers_TRE_2023/solutions/real/lockernyc_mobile_pickups/bounds.json"
```

输入文件 SHA-256 为 `cb8cbb77997bca8e63cd7634b1af6ff34554835fa76e9d10ab6d021cd27e1a18`。

# P0463　配送中心、卫星转运点与客户配送路线选择问题

实例 `lockernyc_two_echelon`　|　最优解

## 求解方法

忽略每趟干线最多支线条数，按最短支线与子集精确划分加一次干线边作为全局下界。可行解达到该下界。

## 结果

目标值为 45237.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0463 real "lockernyc_two_echelon" --strict --solution "optimization_problem_sets/01a_freight_delivery/Chance-Constrained-Two-Echelon-Delivery_TS_2023/solutions/real/lockernyc_two_echelon/optimal_solution.json"
```

输入文件 SHA-256 为 `01d5fd3bfe70d3475bb9e983cf47147949c6a78aca2ee4bcfc0bc10823ee9810`。

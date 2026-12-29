# P0443　多式联运货运车辆配置、服务频次、运价与货量分配问题

实例 `rhine_service_choice`　|　最优解

## 求解方法

先固定货运车队及班次频率，再逐线路核对各运输方式共享的运力。汇总运输收入与配置支出，核对以欧元计的上下界。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 1696314.236111111。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0443 real "rhine_service_choice" --strict --solution "optimization_problem_sets/01a_freight_delivery/Shipper-Choice-Freight-Network-Pricing_TRE_2024/solutions/real/rhine_service_choice/optimal_solution.json"
```

输入文件 SHA-256 为 `dc2c53f651f5e88acc398a92397a5b2c7da00ca8b48031702c25bb06250464f5`。

# P0363　分时电价下的电动车配送与充放电安排

实例 `P0363-ORTEC-GROCERY-V2G-689`　|　参考解

## 求解方法

按车辆解码选中的有向弧，沿路线更新取送时间、载荷与电量。将充电区间与分时价格逐段相交计算费用，再核查所有客户与车队约束。

## 结果

参考值为 121.93702993106061。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0363 real "P0363-ORTEC-GROCERY-V2G-689" --strict --solution "optimization_problem_sets/01a_freight_delivery/Electric-Delivery-Charging-Discharging_TRC_2021/solutions/real/P0363-ORTEC-GROCERY-V2G-689/reference_solution.json"
```

输入文件 SHA-256 为 `5fe157136799da8a01b7ab576a14d0a9383b40e958cb09def7b73d2eb9309d5b`。

# P0019　乘客耐心尚未揭示时的实时网约车推荐

实例 `P0019-REAL45-R3`　|　参考解

## 求解方法

第一时段两独立子系统以泊松均匀化向下取整计算收益和期末联合分布。第二时段与最小成功率的单队列按总库存耦合，司机离开按序号耦合。每次匹配的第一类条件比例不低于记录值。以指数衰减的有理上下界和向后修正的对偶价格对任意非预见性策略定界。原256条仿真均值只作可行性核验。

参考量为 256 条路径上的样本均值。

## 结果

参考值为 12812367.63671875。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0019 real "P0019-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Real-Time-Ride-Sharing-Matching_StochSys_2020/solutions/real/P0019-REAL45-R3/reference_solution.json"
```

输入文件 SHA-256 为 `024e0fb3fb5927224239602fc01b3d035c832b8e4a7421857b13d69409995778`。

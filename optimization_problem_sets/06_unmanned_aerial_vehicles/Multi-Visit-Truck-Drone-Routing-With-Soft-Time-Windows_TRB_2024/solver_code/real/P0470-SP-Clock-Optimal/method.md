# P0470　卡车与无人机启用、配送路径及等待时间规划问题

实例 `P0470-SP-Clock-Optimal`　|　参考解

## 求解方法

联合记录卡车访问顺序、无人机出动及回收位置。逐段更新交付和取件带来的载荷变化，比较车机到达时刻后计入等待及启用成本。

## 结果

参考值为 355.69009166666666。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0470 real "P0470-SP-Clock-Optimal" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Multi-Visit-Truck-Drone-Routing-With-Soft-Time-Windows_TRB_2024/solutions/real/P0470-SP-Clock-Optimal/reference_solution.json"
```

输入文件 SHA-256 为 `a5447b5ca38aaedf2d5f12459b1156a6bf1e3df32304b6b5ba99a82359075565`。

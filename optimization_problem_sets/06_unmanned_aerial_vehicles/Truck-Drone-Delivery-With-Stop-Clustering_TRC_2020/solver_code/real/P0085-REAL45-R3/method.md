# P0085　选择现有停靠点的卡车与无人机联合配送

实例 `P0085-REAL45-R3`　|　最优解

## 求解方法

在分数解上逐客户计算分配流至仓库的最小割，分离分配连通不等式。按机数引入取整的最低站数约束，对称路程用无向环表达，按原载重限制筛选可服务对，整数解回调消除不经过仓库的子环。沿环定向并给未访问点赋序号 1。129 个点、每站最多 7 个分配，至少需要 19 站。

## 结果

目标值为 31.43399681235475。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0085 real "P0085-REAL45-R3" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Truck-Drone-Delivery-With-Stop-Clustering_TRC_2020/solutions/real/P0085-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `1efd007beab66484cf38be0dab57cd383ceeb80193435c539999389492c8edac`。

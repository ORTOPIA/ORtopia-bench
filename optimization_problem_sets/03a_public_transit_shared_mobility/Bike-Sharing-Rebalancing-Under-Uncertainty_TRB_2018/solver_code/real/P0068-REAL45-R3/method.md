# P0068　需求不确定时的共享单车再平衡

实例 `P0068-REAL45-R3`　|　最优解

## 求解方法

同一条调度路线覆盖全部 13 站，每个情景按 0 至 4 的车载量动态规划，保留全部情景、站容及有向距离。对调序和倒序作局部搜索取得可行上界，随后用里程剪枝和逐情景精确递推验证全局界。

## 结果

目标值为 17140.365383726967。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0068 real "P0068-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Bike-Sharing-Rebalancing-Under-Uncertainty_TRB_2018/solutions/real/P0068-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `1b7e4d2abca7172bea4509ad1b56afc8fd9ace5dd9dc9e2e4ab73b88146a8b95`。

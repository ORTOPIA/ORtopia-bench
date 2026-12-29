# P0322　灾害救援物资配送与伤员转运

实例 `P0322-Tainan-Relief-Fleet`　|　最优解

## 求解方法

对全部 524288 个需求区子集分离物资与伤员联合整数容量割，并分别处理包含救助点的割。两类物资共用相同起点、通道与容量，按各目的地精确拆回原整数品类，另解反向伤员流后重放原约束。

## 结果

目标值为 26010.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0322 real "P0322-Tainan-Relief-Fleet" --strict --solution "optimization_problem_sets/10_emergency_response/Relief-Delivery-And-Casualty-Evacuation_TRE_2012/solutions/real/P0322-Tainan-Relief-Fleet/optimal_solution.json"
```

输入文件 SHA-256 为 `4947d0479e097d6895e2d2e82413fa01d6d81daf17746dd96d7bf753821300a1`。

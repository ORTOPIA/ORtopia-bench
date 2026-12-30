# P0493　考虑交通与环境成本的快充设施选址

实例 `P0493-REAL45-R3`　|　上下界

## 求解方法

按选址重算交通流和快充需求，核对设施容量及环境费用。以完整部署方案与相同路网的全局证书确定目标区间。

## 结果

下界约为 98.28889368184，上界约为 98.43060803939。相对界宽约为 0.143974%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0493 real "P0493-REAL45-R3" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Stochastic-Electric-Vehicle-Fast-Charging-Facility-Deployment_TRE_2021/solutions/real/P0493-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `e19ac3402f8a2217d1f231d5c19b2e1264f02e8a0719a8fdfadb71fb42a90915`。

# P0173　电动公交接续充电与站点能源投资

实例 `I011`　|　上下界

## 求解方法

以事件间隔内的车辆接续与混合功率充电桩容量建立下界。按站点和桩型逐分钟核验候选方案，并在各情景中重算能量平衡及费用现值。

## 结果

下界约为 608.73，上界约为 608.7747604489。相对界宽约为 0.00735255%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0173 real "I011" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Solar-And-Storage-Planning_TRD_2025/solutions/real/I011/bounds.json"
```

输入文件 SHA-256 为 `5f2327b2a72f5023dca8737cc294ca4e5765ad029ea25a0eb58c090c82ac3688`。

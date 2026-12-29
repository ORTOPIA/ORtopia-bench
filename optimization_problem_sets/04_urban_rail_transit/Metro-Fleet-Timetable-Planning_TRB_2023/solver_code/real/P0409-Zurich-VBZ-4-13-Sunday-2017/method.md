# P0409　轨道车辆配置与分钟级列车开行安排

实例 `P0409-Zurich-VBZ-4-13-Sunday-2017`　|　最优解

## 求解方法

两目标系数乘积与偏差权重逐项一致，可行域未变，沿用原档匹配点值。

## 结果

目标值为 17.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0409 real "P0409-Zurich-VBZ-4-13-Sunday-2017" --strict --solution "optimization_problem_sets/04_urban_rail_transit/Metro-Fleet-Timetable-Planning_TRB_2023/solutions/real/P0409-Zurich-VBZ-4-13-Sunday-2017/optimal_solution.json"
```

输入文件 SHA-256 为 `77551848ed455f3c6b826a7929606b396bf98f3a82735f314b812832419a312f`。

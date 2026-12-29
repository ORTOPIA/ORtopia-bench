# P0526　救护车驻点

实例 `P0526-R2-PGH-EMS-MDP`　|　参考解

## 求解方法

沿需求过程按策略表分配可用救护车并更新车辆所处位置。对驻点或调度决策作局部替换，重新计算响应成本并检查覆盖。

## 结果

参考值为 7.575735137301948。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0526 real "P0526-R2-PGH-EMS-MDP" --strict --solution "optimization_problem_sets/10_emergency_response/Dynamic-Ambulance-Redeployment_IJOC(UTD-24)_2010/solutions/real/P0526-R2-PGH-EMS-MDP/reference_solution.json"
```

输入文件 SHA-256 为 `7c0b09596b592dd41c3a9d326fef734a136c163da80926f0900b179c0faedf25`。

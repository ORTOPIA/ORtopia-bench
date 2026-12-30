# P0436　设备故障下的配电网分阶段运行与储能规划

实例 `P0436-CINELDI-20180101-8H`　|　上下界

## 求解方法

按故障发生次序递推配电运行状态，将每个阶段的供电与前期可用设备连接。以全局支配证书核对方案，计算容差为 1e-8。

## 结果

下界约为 794.34904，上界约为 794.36088。相对界宽约为 0.00149051%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0436 real "P0436-CINELDI-20180101-8H" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Distribution-Grid-Storage-And-Recovery_IJOC(UTD-24)_2022/solutions/real/P0436-CINELDI-20180101-8H/bounds.json"
```

输入文件 SHA-256 为 `cb6cfd6c8aa133d272a43f86c515561e7dffee52b88bc04a5be75249246e37ee`。

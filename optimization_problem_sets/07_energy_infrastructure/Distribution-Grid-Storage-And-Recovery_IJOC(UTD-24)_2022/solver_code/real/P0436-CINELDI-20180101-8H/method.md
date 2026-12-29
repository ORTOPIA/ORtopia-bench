# P0436　设备故障下的配电网分阶段运行与储能规划

实例 `P0436-CINELDI-20180101-8H`　|　最优解

## 求解方法

按故障发生次序递推配电运行状态，将每个阶段的供电与前期可用设备连接。以全局支配证书核对方案，计算容差为 1e-8。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 1048.4879131014072。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0436 real "P0436-CINELDI-20180101-8H" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Distribution-Grid-Storage-And-Recovery_IJOC(UTD-24)_2022/solutions/real/P0436-CINELDI-20180101-8H/optimal_solution.json"
```

输入文件 SHA-256 为 `c7521b0b88626c610289d71bd5110254f22b6c7eaa89e84bb333df2c95e63947`。

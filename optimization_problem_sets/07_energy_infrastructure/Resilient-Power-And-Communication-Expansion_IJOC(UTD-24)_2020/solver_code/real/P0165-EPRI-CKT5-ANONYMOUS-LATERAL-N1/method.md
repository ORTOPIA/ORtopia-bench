# P0165　韧性配电与控制通信网络投资

实例 `P0165-EPRI-CKT5-ANONYMOUS-LATERAL-N1`　|　最优解

## 求解方法

不装备用时各缺供割对应必选加固，源控制的唯一通信路径亦必选。两项下界由该候选达到。安装备用的最低投资大于该上界。

## 结果

目标值为 24813.135768362758。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0165 real "P0165-EPRI-CKT5-ANONYMOUS-LATERAL-N1" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Resilient-Power-And-Communication-Expansion_IJOC(UTD-24)_2020/solutions/real/P0165-EPRI-CKT5-ANONYMOUS-LATERAL-N1/optimal_solution.json"
```

输入文件 SHA-256 为 `4ec9117407e65d6967d6120fdf5e4815304d1a2ec5545758b286e94ed704145a`。

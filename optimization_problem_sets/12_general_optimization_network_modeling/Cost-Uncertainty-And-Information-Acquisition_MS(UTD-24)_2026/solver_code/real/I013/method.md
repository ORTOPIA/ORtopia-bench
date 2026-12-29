# P0044　费用不确定时的事先行动与信息获取安排

实例 `I013`　|　最优解

## 求解方法

按可观察信息构造仿射响应。逐端点检查可行性并计算最坏费用，利用端点给出的必要成本下界证明取等。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 50.2906083562998。

## 核验

先按 parts.json 的顺序合并 native-coefficients.bin.zst 各分片。保留压缩格式并安装 zstandard。

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0044 real "I013" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Cost-Uncertainty-And-Information-Acquisition_MS(UTD-24)_2026/solutions/real/I013/optimal_solution.json"
```

输入文件 SHA-256 为 `16a24250baeef7569ba5a24834dbb7129a87a0541eb52bc698260d57cf2e0ac0`。

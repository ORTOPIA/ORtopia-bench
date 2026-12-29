# P0176　交流电网的发电出力与支路潮流安排

实例 `I011`　|　上下界

## 求解方法

用母线电压和相角恢复支路有功、无功及损耗，逐节点验证功率平衡。由可行机组出力计算费用上界，与同版全局下界配对。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

下界约为 388138.95087933，上界约为 388168.30715252，相对界宽为 0.0075627692%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0176 real "I011" --strict --solution "optimization_problem_sets/07_energy_infrastructure/AC-Power-Flow-And-Generation-Dispatch_IJOC(UTD-24)_2023/solutions/real/I011/bounds.json"
```

输入文件 SHA-256 为 `58d41a842089ab137434bb7a9f84efd652787a8abfaaf34b5e9e96c3d80f9050`。

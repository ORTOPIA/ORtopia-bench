# P0198　按内部短路径划分网络群组

实例 `I011`　|　上下界

## 求解方法

在稀疏邻接表上检查选中的群组，按位解码边选择，核对群组内部的短路径条件。用完整可行划分得到费用上界，以同一张图的全局下界比较。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

下界约为 107132817，上界约为 107242070，相对界宽为 0.10187513%。端点以结果文件中的原始数值为准。

## 核验

核验器由同目录的压缩分片恢复邻接数组，并核对各段与完整数组的 SHA-256。

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0198 real "I011" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Low-Diameter-Network-Clustering_IJOC(UTD-24)_2026/solutions/real/I011/bounds.json"
```

输入文件 SHA-256 为 `c53d29f2471ce512a32e4d96b944f08b21762984a5b55fba4cc636dd420b965e`。

# P0199　多式联运货运网络的事前准备与中断恢复

实例 `P0199-REAL45-R3`　|　上下界

## 求解方法

先固定所有情景共享的事前准备，再按中断情景安排货流。逐层检查网络守恒、运力及跨方式衔接，合并第一阶段与补救成本。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

下界约为 558.71739507402，上界约为 560.54017542308，相对界宽为 0.32518282%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0199 real "P0199-REAL45-R3" --strict --solution "optimization_problem_sets/01a_freight_delivery/Resilient-Intermodal-Freight-Planning_TRE_2024/solutions/real/P0199-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `a514cd915a296188e5c2f30a2487b395953e317d9c217239bda4cbb919e7347b`。

# P0201　给定线路可用状态下的输电网运行安排

实例 `P0201-Southern-Chile-Switching`　|　最优解

## 求解方法

全拓扑公共运输松弛的精确对偶下界与原混合整数直流潮流可行解相等

1. 对任意线路投切和过载开关，启用或关闭线路的流量均在包含0的物理容量与峰值热限交集中。以此公共容量构造运输松弛，仅在求下界时取消相角耦合，保持各节点平衡、机组上下界、爬坡和缺供惩罚。
2. 带符号流量平移至非负变量，浮点单纯形只识别基。以有理高斯消元重新求基变量及转置乘子，逐行验证弱对偶方向、约化成本与互补，故下界对所有线路组合有效。
3. 恢复全部直流相角关系、给定停运线路及两侧大M限制。按实际绝对潮流超过额定值与否填过载二元标记。原始精确分数解核过所有节点、线路、发电成本和整数逻辑。
4. 原模型可行方案费用恰等于公共下界，故所有投切策略中不可能再降低目标。

## 结果

目标值为 10435.984282155754。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0201 real "P0201-Southern-Chile-Switching" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Wildfire-Aware-Transmission-Switching_IJOC(UTD-24)_2026/solutions/real/P0201-Southern-Chile-Switching/optimal_solution.json"
```

输入文件 SHA-256 为 `8364607b44e4dd74c1874c8fc257ac94b1d1db499cdd4c1c90b634826fa3675b`。

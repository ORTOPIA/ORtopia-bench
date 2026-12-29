# P0035　车辆电池提供可靠调频服务的充放电安排

实例 `P0035-REAL45-R3`　|　最优解

## 求解方法

原鲁棒线性规划的窗口动态规划等价式和精确基解对偶证书

1. 每个时隙非负购电和调频变量保留，按(27)(28)建立额定功率和损耗两支上图。净电量逐期递推。激活预算恰为1格。
2. 对任一前缀及非负权h，令Pₜ=max(Pₜ₋₁,Pₜ₋w+hₜ)，非正下标取零。最优选点间距至少w。对(34)相应不重叠约束求和，任何非负覆盖的和至少为Pₜ。反向递推的相邻差给出Θ，Λ取0，逐前缀逐点核验覆盖且等号可达。(35)全窗同理取最大单点，故对原LP的投影等价。
3. 精确等价LP写成min cᵀx，x非负，包含等式和≤不等式。浮点单纯形只选取基，随后用有理数消元独立求基变量和转置乘子，逐项核Ax≤b、等式、y≤0（等式行自由）、Aᵀy≤c及互补。
4. 原始目标与对偶下界精确相等。rational_basis.json 含完整有理向量和按原格式输出前的精确策略，候选为原核验器要求的数值投影。

## 结果

目标值为 0.34667120699135934。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0035 real "P0035-REAL45-R3" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Vehicle-To-Grid-Frequency-Regulation_MSOM(UTD-24)_2024/solutions/real/P0035-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `169ca934de89c82246d282c015abaa28a1cb076372e03b83fea51fe465ca8b56`。

# P0442　混合车流中网联自动驾驶车辆加速度与车间距规划问题

实例 `openacc_astazero`　|　最优解

## 求解方法

整数Hankel矩阵、精确有理共轭下界与可行轨迹等值

1. 式(50b,d,e)唯一决定z、间距和输入，代回后令q=scale²。用整数行B表示全部Hankel线性映射。q倍原目标等于Σ权重×(Bᵢg−bᵢ)²+qρ‖g‖²，ρ>0。其余行表示原式(46)和车间耦合等式。
2. 按四辆车的分块列重建BBᵀ。原候选整系数α、分母D给出g=Bᵀα/(qD)，逐项验证原等式、160项盒约束及加权残差的精确关系。
3. 取y=−ρα/D。每个二次项用wr²≥2yr−y²/w下界，等式行乘子自由，盒约束乘子取零。对任意g配方得原目标下界 (−2yᵀb−Σ代价行yᵢ²/wᵢ−yᵀBBᵀy/(qρ))/q。
4. 该有理下界与候选原目标精确相同。ρ>0保证系数向量唯一，其他原变量由等式唯一恢复。

## 结果

目标值为 33.50604171786877。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0442 real "openacc_astazero" --strict --solution "optimization_problem_sets/03b_road_planning_vehicle_control/Mixed-Traffic-Speed-And-Spacing-Control_TRC_2023/solutions/real/openacc_astazero/optimal_solution.json"
```

输入文件 SHA-256 为 `93e1d6df29e4b842d15b8221ccb1aba61e62b790782a7dfd3a71b2bdacc5fcad`。

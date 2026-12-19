# Impulse Control of Brownian Motion: The Constrained Average Cost Case

[简体中文](README.md) · [English](README.en.md)

**P0523** · 仓储、物流与供应链

连续库存的双向调整

## 业务场景

制造商以连续波动的库存满足生产需要。库存触及零时可以加急补货，触及上方触发水平时可以削减来货。每次常规调整都收取固定费用和按数量计费的费用。制造商需要在仓储容量与双向调整限额内，选择两个重置水平和一个上方触发水平，使无限期的长期平均成本最低。

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

![数学模型 1/4](assets/mathematical_model/page-01.svg)

![数学模型 2/4](assets/mathematical_model/page-02.svg)

![数学模型 3/4](assets/mathematical_model/page-03.svg)

![数学模型 4/4](assets/mathematical_model/page-04.svg)
<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景](problem_description/model_details_CN.md)

十个合成实例均提供连续原模型参考策略及全局最优值区间，也提供有限网格上的最优可行控制带。标准提交对应网格任务，求解时可用 `--target continuous` 选择连续原模型。逐块计算与 Gurobi 的完整网格线性规划得到一致结果，三个大例各含 2,315,250 个变量和 1,157,626 条结构等式。十例里，网格相对连续最优成本的最大差距上界约为 0.05226%。[十例输入、结果与范围](data_instances/README.md)

## 复现与校验

环境需要 Python 3.10 或更新版本、NumPy、mpmath、SciPy 与 SymPy。默认网格路径使用 gurobipy 13 及有效许可证。加 `--no-gurobi` 可用占用率方程消元求取同一网格解。连续证书使用独立的区间根核验和原文边值方程。

```shell
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file regenerated/instance.json --output reproduced/solution.json
python solver_code/native_check.py --instance-file regenerated/instance.json --solution reproduced/solution.json --output reproduced/check.json
```

[生成器](generator.py) · [求解器](solver_code/solver.py) · [核验器](solver_code/native_check.py) · [提交模板](solution_template.json)

<!-- benchmark:paper-citation:start -->
## 论文来源

Melda Ormeci, J. G. Dai, John Vande Vate (2008). Impulse Control of Brownian Motion: The Constrained Average Cost Case. *Operations Research*, 56(3), 618–629. [DOI](https://doi.org/10.1287/opre.1060.0380)
<!-- benchmark:paper-citation:end -->

[论文期刊版](paper.pdf)

<!-- scenario-figure:start -->
## 场景图

![库存触及零时补至 q，触及上界 S 时调低至 Q。控制带的选择受库容和单次调整幅度限制，目标是最小化长期平均成本。](assets/scene_zh.png)

库存触及零时补至 q，触及上界 S 时调低至 Q。控制带的选择受库容和单次调整幅度限制，目标是最小化长期平均成本。
<!-- scenario-figure:end -->


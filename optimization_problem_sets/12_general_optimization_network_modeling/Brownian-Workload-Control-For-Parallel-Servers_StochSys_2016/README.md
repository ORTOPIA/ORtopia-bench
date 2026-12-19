# Dynamic Scheduling for Parallel Server Systems in Heavy Traffic: Graphical Structure, Decoupled Workload Matrix and Some Sufficient Conditions for Solvability of the Brownian Control Problem

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0506** · 通用优化与网络建模

并行服务网络的布朗工作量反射控制

## 业务场景

系统初始为空，每类作业都有一个容量无限的缓冲区。作业从外部到达，接受一次服务后离开。多台服务能力各异的服务器并行工作。一台服务器可以处理多类作业，同一类作业也可能由多台服务器处理。因此，一次调度既会影响某一缓冲区的积压，也会影响其他类别可用的服务能力。管理者希望使期望折现持有成本最小。

<!-- scenario-figure:start -->
![并行服务网络的布朗工作量反射控制](assets/scene_zh.png)

并行服务网络的布朗工作量反射控制
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

![数学模型 1/7](assets/mathematical_model/page-01.svg)

![数学模型 2/7](assets/mathematical_model/page-02.svg)

![数学模型 3/7](assets/mathematical_model/page-03.svg)

![数学模型 4/7](assets/mathematical_model/page-04.svg)

![数学模型 5/7](assets/mathematical_model/page-05.svg)

![数学模型 6/7](assets/mathematical_model/page-06.svg)

![数学模型 7/7](assets/mathematical_model/page-07.svg)

<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

布朗工作量控制策略成本。

10 例均证明所给策略在原文式 (7.2) 的布朗工作量控制模型中最优。成本按实例分别给出闭式值或经验证的数值区间。

[查看十个实例的规模、策略及评价依据](data_instances/README.md)

## 复现与校验

[实例生成器](generator.py) · [求解代码](solver_code/solver.py) · [校验代码](solver_code/check_feasibility.py) · [提交模板](solution_template.json)

以下命令从本题目录运行。核验器重算登记策略及其评价。

```shell
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I001/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution reproduced/solution.json
```

## Lean 数学验证

给定控制矩阵作用后的位移，在整数刻度上检查一维工作量平衡；自由输入与位移均可带符号。
[原式](mathematical_model.tex#L28-L29) · [公式与正反例](lean/Standard.lean)

在给定带滤过的布朗空间上按几乎必然的路径等式消去工作量，保留控制、非负锥与折现成本。另证给出两个保持位移和路径性质的列映射时，全列和约化控制有相同的可达成本。

给定布朗输入、矩阵作用、成本泛函对不可区分路径的不变性和矩阵和保持适应性及路径正则性。列映射定理还要求给出双向列表示；不在此推导图论锥相等或验证有限排队系统的扩散极限。

[L15–47](mathematical_model.tex#L15-L47), [L270–284](mathematical_model.tex#L270-L284) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0506
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

V. Pesic, R. J. Williams (2016). Dynamic Scheduling for Parallel Server Systems in Heavy Traffic: Graphical Structure, Decoupled Workload Matrix and Some Sufficient Conditions for Solvability of the Brownian Control Problem. *Stochastic Systems*. [DOI](https://doi.org/10.1287/14-SSY163) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

# Dynamic Scheduling of a Multiclass Queue in the Halfin–Whitt Heavy Traffic Regime

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0507** · 通用优化与网络建模

多类队列在多服务器重负荷条件下的调度

## 业务场景

一家呼叫中心将服务能力相同的坐席集中调度，每位坐席都能服务所有类别的顾客。同一类别的顾客按到达顺序接受服务。服务可以中断，随后从中断处继续，既无额外代价，也无效率损失。当坐席全部繁忙时，调度者决定让哪类顾客等待。这项选择同时影响等待成本和顾客放弃等待的风险。

<!-- scenario-figure:start -->
![多类队列在多服务器重负荷条件下的调度](assets/scene_zh.png)

多类队列在多服务器重负荷条件下的调度
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

![数学模型 1/4](assets/mathematical_model/page-01.svg)

![数学模型 2/4](assets/mathematical_model/page-02.svg)

![数学模型 3/4](assets/mathematical_model/page-03.svg)

![数学模型 4/4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

扩散调度策略成本。

原文式 (16)–(20) 的扩散调度模型中，三个小实例、medium_01 和 large_01 的策略有最优性证明；其余五例给出可行策略及其成本区间。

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

式 (17) 中两类扩散调度的整数取值截面。
[原式](mathematical_model.tex#L20-L23) · [公式与正反例](lean/Standard.lean)

把各状态、各类的等待量作为独立反馈变量，加等式 qᵢ(x)=xᵢ−uᵢ(x)。对任意服务反馈及其成本，构造与消去等待变量，保持动作约束、受控漂移及持有成本。

固定初态、协方差和贴现率下的扩散路径律与期望成本作为公共算子；未证明随机微分方程解的存在性，亦未将有限服务器队列与扩散极限判为等价。

[L11–23](mathematical_model.tex#L11-L23), [L27–37](mathematical_model.tex#L27-L37), [L39–47](mathematical_model.tex#L39-L47) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0507
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

J. Michael Harrison, Assaf Zeevi (2004). Dynamic Scheduling of a Multiclass Queue in the Halfin–Whitt Heavy Traffic Regime. *Operations Research*. [DOI](https://doi.org/10.1287/opre.1030.0084) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

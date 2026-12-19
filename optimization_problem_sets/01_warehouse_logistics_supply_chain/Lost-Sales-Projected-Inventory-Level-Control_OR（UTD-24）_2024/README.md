# Projected Inventory-Level Policies for Lost Sales Inventory Systems: Asymptotic Optimality in Two Regimes

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0519** · 仓储、物流、供应链

带提前期的失销库存系统中选择投影库存目标

## 业务场景

企业在每期期初复核库存。它先接收当期到货，查看可用库存和在途订单，再按固定的补货提前期下单。随后，当期需求由可用库存满足。未能满足的需求当期流失，期末剩余库存结转至下一期。企业为新订单到货时的预期库存设定一个统一的目标水平，并选择使长期平均持有成本和销售损失成本之和最低的目标。

<!-- scenario-figure:start -->
![带提前期的失销库存系统中选择投影库存目标](assets/scene_zh.png)

带提前期的失销库存系统中选择投影库存目标
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

模型附录中的混合 Erlang 分布尾部证书属于早期算例。本批十例采用三点需求和一期提前期，使用相对价值函数的残差给出固定目标策略的长期平均成本区间。

![数学模型 1/3](assets/mathematical_model/page-01.svg)

![数学模型 2/3](assets/mathematical_model/page-02.svg)

![数学模型 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

无限期库存策略平均成本区间。

[查看十个实例的规模、策略及评价依据](data_instances/README.md)

## 复现与校验

[实例生成器](generator.py) · [求解代码](solver_code/solver.py) · [校验代码](solver_code/check_feasibility.py) · [提交模板](solution_template.json)

以下命令从本题目录运行。核验器重算登记策略及其评价。

```shell
python -m pip install -r solver_code/requirements.txt
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I001/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution reproduced/solution.json
```

## Lean 数学验证

在非负整数网格上，失销量的正部公式等价于失销量加已满足需求等于总需求。
[原式](mathematical_model.tex#L36-L38) · [公式与正反例](lean/Standard.lean)

对同一目标库存、同一可用库存和订货路径，双向引入或消去每期末存货及失销量；保留在途订单、条件投影订货、无限期持有与失销费用的平均成本上极限。

适用于正提前期。模型给定条件期望、期望和上极限。式 (4) 给出条件期望订货规则。证明未推导式 (31) 的平均成本率恒等式、最优目标水平，或与所有可行订货策略的最优值相等。

[L5–14](mathematical_model.tex#L5-L14), [L18–40](mathematical_model.tex#L18-L40), [L45–56](mathematical_model.tex#L45-L56), [L70–91](mathematical_model.tex#L70-L91) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0519
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Willem van Jaarsveld, Joachim Arts (2024). Projected Inventory-Level Policies for Lost Sales Inventory Systems: Asymptotic Optimality in Two Regimes. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2021.0032) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

# Optimal Policies for Dynamic Pricing and Inventory Control with Nonparametric Censored Demands

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0516** · 金融与商业

需求截尾条件下的联合定价与订货

## 业务场景

在 `P_4` 中，企业在有限个销售期内经营一种商品。每期期初，企业先观察库存，再确定售价和订货后的目标库存。订货立即到货，单位采购成本为零。售价影响需求，备货量则决定企业能满足多少需求，以及能从销量中了解多少需求信息。商品售罄后，超过现有库存的需求随即流失，企业无法观察其数量。

<!-- scenario-figure:start -->
![需求截尾条件下的联合定价与订货](assets/scene_zh.png)

需求截尾条件下的联合定价与订货
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

![数学模型 1/3](assets/mathematical_model/page-01.svg)

![数学模型 2/3](assets/mathematical_model/page-02.svg)

![数学模型 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

同一定价和订货策略在两种需求环境的利润。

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

非负整数网格上，将销量等于需求与备货量的最小值改写为损失销量等于超出库存的正部。
[原式](mathematical_model.tex#L14-L15) · [公式与正反例](lean/Standard.lean)

给定同一历史定价和订货策略，显式引入或消去截尾销量与单期利润变量；保留可行备货、价格区间、库存转移和有限期望利润。

允许观察的历史、需求冲击和概率算子由输入给出。销售历史须依原文构造。该证明不估计未知需求，也不证明先知或学习策略最优。

[L6–18](mathematical_model.tex#L6-L18), [L20–31](mathematical_model.tex#L20-L31) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0516
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Boxiao Chen, Yining Wang, Yuan Zhou (2024). Optimal Policies for Dynamic Pricing and Inventory Control with Nonparametric Censored Demands. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2023.4859) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

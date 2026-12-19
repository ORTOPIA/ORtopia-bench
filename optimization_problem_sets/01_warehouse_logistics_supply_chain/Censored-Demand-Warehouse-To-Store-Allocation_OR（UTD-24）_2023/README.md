# Inventory Control and Learning for One-Warehouse Multistore System with Censored Demand

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0514** · 仓储、物流、供应链

销量观测受限时从一个仓库向多店分货

## 业务场景

销售季开始时，一家快时尚零售商在中央仓库备有固定数量的某种商品。每一期，零售商要决定向各门店发多少货，以及在仓库中保留多少货供以后分配。销售季内仓库不再接受外部补货。商品可以跨期保存，运输只从仓库发往门店，发出的商品即时到店。门店一旦售罄，零售商只能看到卖出了多少件，无法观测超出销量的需求。模型 (P) 将这一分配问题表述为有界连续需求下的有限期随机控制问题。

<!-- scenario-figure:start -->
![销量观测受限时从一个仓库向多店分货](assets/scene_zh.png)

销量观测受限时从一个仓库向多店分货
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

模型附录中的库存探测、DBS 调参与定理核验属于早期算例。本批十例使用两期等量配送策略，分别给出它在两种连续需求环境下的精确期望成本。

![数学模型 1/3](assets/mathematical_model/page-01.svg)

![数学模型 2/3](assets/mathematical_model/page-02.svg)

![数学模型 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

同一调拨策略在两种需求环境的成本。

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

单店单期订货后库存至少为期初库存，与发货量非负等价，逐式检查取非负整数单位。
[原式](mathematical_model.tex#L15-L16) · [公式与正反例](lean/Standard.lean)

对同一历史到发货量的映射及同一成本，双向转换订货后库存与发货量；保留各店存货转移、整仓累计发货上限、处置成本和政策期望成本。

观测历史、需求、期望及几乎必然算子为输入，标量需满足实数的加减抵消和次序平移律。未形式化需求密度、DBS 或其遗憾界。

[L7–31](mathematical_model.tex#L7-L31), [L47–61](mathematical_model.tex#L47-L61) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0514
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Recep Yusuf Bekci, Mehmet Gümüş, Sentao Miao (2023). Inventory Control and Learning for One-Warehouse Multistore System with Censored Demand. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2021.0694) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

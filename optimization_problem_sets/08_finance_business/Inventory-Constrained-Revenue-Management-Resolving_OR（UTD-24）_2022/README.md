# Constant Regret Resolving Heuristics for Price-Based Revenue Management

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0515** · 金融与商业

库存约束下的动态定价与滚动重求解

## 业务场景

零售商以给定的库存开始一个销售季。每个销售期开始时，零售商观察各产品的库存，在当期需求揭晓前公布价格。整组价格决定当期需求的分布。每种产品的销量以其期初库存为上限，期末结存则决定下一期定价时可供销售的库存。零售商要选择一套定价策略，使整个销售季的期望收入最大。

<!-- scenario-figure:start -->
![库存约束下的动态定价与滚动重求解](assets/scene_zh.png)

库存约束下的动态定价与滚动重求解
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

原模型可执行定价策略收入。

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

在非负整数网格上，单品销量等于需求和库存的较小者，与同时不超过两者且达到其中一个的约束等价。
[原式](mathematical_model.tex#L17-L21) · [公式与正反例](lean/Standard.lean)

在论文假设的双射上，用平均需求向量替代报价向量；对同一历史报价规则，双向保留库存转移、售罄上限、与价格相关的冲击和期望收入。

价格域、可达需求域、双射、随机历史和条件于策略的积分算子由模型给定。采用式 (1) 的受限销量。未核验概率正则性、滚动算法的表现或最优性。

[L6–27](mathematical_model.tex#L6-L27), [L29–34](mathematical_model.tex#L29-L34), [L63–70](mathematical_model.tex#L63-L70), [L93](mathematical_model.tex#L93) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0515
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Yining Wang, He Wang (2022). Constant Regret Resolving Heuristics for Price-Based Revenue Management. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2021.2219) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

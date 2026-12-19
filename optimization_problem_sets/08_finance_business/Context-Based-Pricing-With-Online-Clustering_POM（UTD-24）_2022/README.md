# Context-Based Dynamic Pricing with Online Clustering

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0518** · 金融与商业

按商品情境定价，在线学习各商品所属的需求簇

## 业务场景

一家线上零售商对每种商品都有充足的库存。部分商品很少被搜索，仅凭单个商品的销售记录，很难判断顾客对价格的反应。如果若干商品具有相同的需求系数，即使它们的可观测特征不同，也可以利用彼此的观测记录学习需求。零售商起初不知道哪些商品共享需求系数，也不知道共有多少个需求簇。

<!-- scenario-figure:start -->
![按商品情境定价，在线学习各商品所属的需求簇](assets/scene_zh.png)

按商品情境定价，在线学习各商品所属的需求簇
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

同一策略在三种环境的收入。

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

在非负整数网格上，报价位于价格区间等价于它相对下界的偏移位于零与区间长度之间。
[原式](mathematical_model.tex#L16-L17) · [公式与正反例](lean/Standard.lean)

对同一历史标价表，消去被搜索商品的实际价格变量，或从表中按商品索引重建；两种写法保留全商品价格上下界和期望收入。

情境内积、需求链接、搜索结果和策略诱导的期望作为公共输入。论文中的未知簇发现、CSMP 学习步骤及遗憾率未形式化。

[L9–20](mathematical_model.tex#L9-L20), [L27–45](mathematical_model.tex#L27-L45), [L47–61](mathematical_model.tex#L47-L61) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0518
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Sentao Miao, Xi Chen, Xiuli Chao, Jiaxi Liu, Yidong Zhang (2022). Context-Based Dynamic Pricing with Online Clustering. *Production and Operations Management*. [DOI](https://doi.org/10.1111/poms.13783) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

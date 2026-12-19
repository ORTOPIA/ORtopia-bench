# Dynamic Pricing and Learning with Finite Inventories

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0517** · 金融与商业

有限库存下的定价和跨销售季需求学习

## 业务场景

卖方在连续多个销售季内，为库存有限且到期失效的产品逐期定价。酒店客房预订就是一例。入住日期一过，当晚未售出的客房便失去了销售机会。卖方知道每季有多长、期初有多少库存，也知道需求函数的形式，但其中两个决定价格如何影响需求的参数未知。一次报价会影响当期收入、留待后续销售的库存，以及可用于今后定价的成交记录。每季结束时，剩余库存失效，历季的报价和成交记录则持续可用。

<!-- scenario-figure:start -->
![有限库存下的定价和跨销售季需求学习](assets/scene_zh.png)

有限库存下的定价和跨销售季需求学习
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

![数学模型 1/2](assets/mathematical_model/page-01.svg)

![数学模型 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

在真实需求参数下计算的策略收入区间。

策略在登记的两种候选价格、两种需求类型和给定先验下达到贝叶斯最优。实例的参考收入区间使用实际需求参数，按所有可达销售历史计算。各决策时点的存货、历史编码与定价动作保存在 `policy.npz`。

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

非重置期的库存递推等价于下一期库存加上本期成交量等于期初库存。成交量取零或一。
[原式](mathematical_model.tex#L29-L31) · [公式与正反例](lean/Standard.lean)

把分开保存的历史价格和成交序列逐期配对；对同一个报价规则和同一条价格、成交与库存路径，双向保留可行性、每季重置、缺货屏蔽及累计期望收入。

伯努利抽样和期望由外部概率空间提供。该证明比较历史表示，没有验证需求曲线的正则性或学习遗憾率。

[L6–18](mathematical_model.tex#L6-L18), [L20–41](mathematical_model.tex#L20-L41) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0517
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Arnoud V. den Boer, Bert Zwart (2015). Dynamic Pricing and Learning with Finite Inventories. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2015.1397) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

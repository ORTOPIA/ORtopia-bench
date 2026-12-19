# Dynamics of Contract Design with Screening

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0510** · 金融与商业

含私人类型和隐藏努力的长期筛选合同

## 业务场景

风险中性的委托人在初始时刻向经理提供两份合约。经理知道自己的固定类型，该类型决定她对报酬的重视程度。经理通过申报类型选择合约，随后自行决定努力水平。委托人只能观察申报和带有噪声的产出历史。因此，每份合约既要让目标类型愿意选择它，也要使该类型愿意执行建议的努力策略。设计同一报酬流时，需要沿同一条公开产出历史跟踪两个延续效用。一个属于如实申报的经理，另一个属于选择这份合约并最优调整努力的另一类型经理。后者称为诱惑价值。

<!-- scenario-figure:start -->
![含私人类型和隐藏努力的长期筛选合同](assets/scene_zh.png)

含私人类型和隐藏努力的长期筛选合同
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

模型附录用两个参与门槛的中点构造对照工资。本批十例采用更接近好类型门槛的工资，精确计算该合同在原无限期模型中的利润。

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

原合同模型下的收益。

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

双聘合同中、给定可实现合约对的初始效用参与及如实报告条件，取整数截面。
[原式](mathematical_model.tex#L25-L30) · [公式与正反例](lean/Standard.lean)

把仅聘好类型及双聘两种方案合并成一个带可选坏类型合同的菜单。分支互推保留同一组报酬与努力合同、参与及真实报告约束；分别使用仅聘的条件利润和双聘的按类型概率加权利润。

合同的可实施性、最优反应效用和各类型的期望利润采用原模型给出的函数。此处核验菜单重构；未形式化布朗控制边值方程。

[L18–32](mathematical_model.tex#L18-L32), [L261–278](mathematical_model.tex#L261-L278), [L282–288](mathematical_model.tex#L282-L288) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0510
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Jakša Cvitanić, Xuhu Wan, Huali Yang (2013). Dynamics of Contract Design with Screening. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1120.1600) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## 实证校准实例

[真实数据来源、模型输入、解与独立验证](empirical_data/empirical_01/README.md)

# Optimal Contract for Machine Repair and Maintenance

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0511** · 金融与商业

设备运行与故障状态下的维护和维修激励合同

## 业务场景

一台机器在运行时为委托人带来收入，停机时收入为零。委托人聘请代理人，在机器运行时进行维护，在机器停机时进行维修。维护可以降低故障率，维修可以提高恢复运行的速率。委托人能观察到机器何时发生故障、何时恢复运行，但努力程度只有代理人自己知道。因此，合同必须使代理人在合作期间的每个时刻都有动力执行当时所需的工作。代理人随时可以退出，退出后的保留效用为零。

<!-- scenario-figure:start -->
![设备运行与故障状态下的维护和维修激励合同](assets/scene_zh.png)

设备运行与故障状态下的维护和维修激励合同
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

同一合同按两种初态分别评价的收益。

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

式 (7) 运行状态取零终止概率的整数激励约束，定义域含跳跃后的参与约束。
[原式](mathematical_model.tex#L93-L99) · [公式与正反例](lean/Standard.lean)

将对两种初始机器状态同时要求的参与和全体可预测努力偏离约束，拆成运行与故障两组条件。两组共用同一合同。显式添加两个初态利润坐标，恢复指定初态的精确收益。

努力的可预测性、承诺效用、支付与终止过程的合法性及条件期望利润按原模型解释。该判据不求解最优合同，也不对两种初态求平均。

[L7–31](mathematical_model.tex#L7-L31), [L66–76](mathematical_model.tex#L66-L76) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0511
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Feng Tian, Peng Sun, Izak Duenyas (2021). Optimal Contract for Machine Repair and Maintenance. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2020.2018) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## 实证校准实例

[真实数据来源、模型输入、解与独立验证](empirical_data/empirical_01/README.md)

# Punish Underperformance with Suspension: Optimal Dynamic Contracts in the Presence of Switching Cost

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0512** · 金融与商业

含暂停、重启和转换成本的动态合同

## 业务场景

每发生一次泊松到达事件，风险中性的委托人就获得一笔收入。风险中性的代理人可以通过付出努力提高到达率，但努力有成本，而且只有代理人自己知道是否付出了努力。委托人能观察到到达事件和工作状态的切换，因此可以根据这些公开记录安排支付和停工。暂时停工会推迟未来的支付，从而产生激励作用。与此同时，停工会降低到达率，复工时还要再付一次启动成本。

<!-- scenario-figure:start -->
![含暂停、重启和转换成本的动态合同](assets/scene_zh.png)

含暂停、重启和转换成本的动态合同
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

原模型可行合同收益。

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

工作状态的整数流报酬必须覆盖努力成本；暂停状态编码为零。
[原式](mathematical_model.tex#L45-L54) · [公式与正反例](lean/Standard.lean)

将状态对查表收费改为仅在暂停转为工作时收取启动费，并把工作期的报酬下界与激励合并为同一条件。证明每个转移的费用相等及每份合同的可行性、贴现收益双向一致。

时间/历史域包含零时刻的初次启动。开关过程、强度可积性、承诺动态以及对运营与支付现金流的贴现期望作为两侧共用的输入。

[L10–28](mathematical_model.tex#L10-L28), [L44–63](mathematical_model.tex#L44-L63), [L116–141](mathematical_model.tex#L116-L141) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0512
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Ping Cao, Peng Sun, Feng Tian (2024). Punish Underperformance with Suspension: Optimal Dynamic Contracts in the Presence of Switching Cost. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2023.4845) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## 实证校准实例

[真实数据来源、模型输入、解与独立验证](empirical_data/empirical_01/README.md)

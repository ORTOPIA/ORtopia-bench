# Optimal Contract to Induce Continued Effort

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0513** · 金融与商业

持续努力的承诺效用控制与激励支付

## 业务场景

每当一个可观察的事件到达，风险中性的委托人就获得一笔收入。风险中性的代理人可以付出努力，提高事件的到达强度，并自行承担努力成本。委托人能观察到每次到达的时刻，无法直接观察努力。双方开始合作前，委托人承诺如何支付报酬以及何时终止合作。委托人的目标是使持续充分努力成为代理人的最优选择，并使自身的期望折现收益最大。合作终止后，事件仍以基准强度到达，相应收入归委托人所有。

<!-- scenario-figure:start -->
![持续努力的承诺效用控制与激励支付](assets/scene_zh.png)

持续努力的承诺效用控制与激励支付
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

原连续模型最优收益。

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

正到达率差下的假设 (2)，对整数数据交叉相乘。
[原式](mathematical_model.tex#L31-L35) · [公式与正反例](lean/Standard.lean)

将全部努力偏离的不等式分解为两层：任何偏离的效用不超过一个辅助上界，该上界不超过充分努力的效用。正向取充分努力效用作为上界，反向用传递性，同时保留停工时基准价值和原合同收益。

给定原文的可预测努力集合、两种努力下的效用和条件期望算子；不推导等贴现率或不同贴现率下的最优得分过程。

[L14–25](mathematical_model.tex#L14-L25), [L32–45](mathematical_model.tex#L32-L45) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0513
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Peng Sun, Feng Tian (2018). Optimal Contract to Induce Continued Effort. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2017.2826) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

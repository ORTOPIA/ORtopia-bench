# Stochastic on-time arrival problem in transit networks

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0503** · 公交与共享出行运营

按到车信息选择候车或乘车以提高准点到达概率

## 业务场景

乘客要沿一座分层公交网络，在期限内抵达唯一的终点站。每次换乘有两条候选线路。先到的车可能车程更长，也可能驶向不同的下一站。乘客观察到站事件后，决定立即上车还是继续等候另一条线，目标是使准点到达的概率最大。

<!-- scenario-figure:start -->
![按到车信息选择候车或乘车以提高准点到达概率](assets/scene_zh.png)

按到车信息选择候车或乘车以提高准点到达概率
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

最优准点概率。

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

以整数分钟检查站点的可达时间域，余下预算及已等候时间均非负。
[原式](mathematical_model.tex#L20-L21) · [公式与正反例](lean/Standard.lean)

对登记的双线路实例族（每条线路有四种含等候与乘车的名义总耗时），用精确整数分子表示分母为 32 的幂的准点概率，证明 Bellman 两动作取最大值与两条上界加确定策略取紧等价，保留起点目标。 联合判据保留逐状态所选线路（含平局中的选择）、整张数值表和起点分子。

使用原文核对稿所述整数名义时长递推作为起点，层数及各层站点数据须有效；连续抖动界和从连续时钟到名义时间的约化未在 Lean 中重证。

[L81–109](mathematical_model.tex#L81-L109) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0503
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Yang Liu, Sebastien Blandin, Samitha Samaranayake (2019). Stochastic on-time arrival problem in transit networks. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2018.11.013) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

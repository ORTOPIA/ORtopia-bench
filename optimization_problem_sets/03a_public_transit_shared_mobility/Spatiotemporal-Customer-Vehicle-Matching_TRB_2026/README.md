# Dynamic random bipartite matching under spatiotemporal heterogeneity

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0500** · 公交与共享出行运营

客户与车辆的集单间隔和分区匹配半径

## 业务场景

出行服务运营方定期将乘客请求与可用车辆配对。延长汇集时间可以增加找到合适车辆的机会，也会让乘客等候更久才进入下一轮匹配。运营方为整个区域选取一个共用的汇集间隔，并为各分区的需求分别设定最大匹配半径。车辆可以跨区接客，允许的最远距离由乘客所在分区决定。

<!-- scenario-figure:start -->
![客户与车辆的集单间隔和分区匹配半径](assets/scene_zh.png)

客户与车辆的集单间隔和分区匹配半径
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

连续匹配策略成本。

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

单区单时点的需求密度变化率、到达率和已求值匹配流出量采用同一整数单位，流出量代表式 (36) 的完整比值。
[原式](mathematical_model.tex#L45-L46) · [公式与正反例](lean/Standard.lean)

在连续匹配模型中引入一条各区各时点的已匹配流量轨迹，使乘客与车辆的密度方程同时减去该流量；消去该轨迹保留同一集单周期、半径、密度及总成本。

在同一有定义的匹配核、距离核、微分、积分及求和解释下成立。未推导原文未给出的端点约定，也不证明连续代理模型与微观二分图相等。

[L7–13](mathematical_model.tex#L7-L13), [L18–29](mathematical_model.tex#L18-L29), [L31–48](mathematical_model.tex#L31-L48) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0500
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Shiyu Shen, Yanfeng Ouyang (2026). Dynamic random bipartite matching under spatiotemporal heterogeneity. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2026.103498) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

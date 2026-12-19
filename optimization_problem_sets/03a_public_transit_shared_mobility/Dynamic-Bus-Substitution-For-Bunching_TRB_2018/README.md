# Dynamic bus substitution strategy for bunching intervention

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0502** · 公交与共享出行运营

用备用公交车替换运营车辆以缓解串车

## 业务场景

公交运营机构在一条双向环线上提供服务，沿线设有两个相距半圈的终点站。模型跟踪其中一个方向的运营班次。一辆车因交通拥堵而晚点时，它与前车的间距可能拉大。间距越大，沿途积累的候车乘客越多，上客又会使这辆车进一步延误。调度员可以派备用车空驶到早到或晚点班次的计划位置，接替该班次。

<!-- scenario-figure:start -->
![用备用公交车替换运营车辆以缓解串车](assets/scene_zh.png)

用备用公交车替换运营车辆以缓解串车
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

![数学模型 1/5](assets/mathematical_model/page-01.svg)

![数学模型 2/5](assets/mathematical_model/page-02.svg)

![数学模型 3/5](assets/mathematical_model/page-03.svg)

![数学模型 4/5](assets/mathematical_model/page-04.svg)

![数学模型 5/5](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

四小时调度策略成本均值及统计区间。

10 个实例编号对应 7 种物理配置。每例的四小时成本取拟合策略在 64 条独立留出路径上的均值，95% 区间反映给定策略和参数下的抽样误差。同目录的 `fitted_policy.json` 保存策略，`divergence_certificate.json` 给出原式 (20) 的无限期未贴现成本在所列条件下发散的证明。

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

单辆备用车的剩余时长按整数刻度计，决策间隔非负，检查式 (26)–(28) 的可用标志。
[原式](mathematical_model.tex#L37-L42) · [公式与正反例](lean/Standard.lean)

把备用车的显式替换后位置代换为原式 (23) 的调派加权和；相同调派动作及各扰动样本保留偏差、剩余时间、位置及一步 Bellman 成本。

沿用原式未调派时位置为零的约定。给定相同的区间内轨迹、成本与期望算子；四小时估计的统计误差和无限期目标是否有限不在此结论内。

[L19–48](mathematical_model.tex#L19-L48), [L182–202](mathematical_model.tex#L182-L202) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0502
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Antoine Petit, Yanfeng Ouyang, Chao Lei (2018). Dynamic bus substitution strategy for bunching intervention. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2018.06.001) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

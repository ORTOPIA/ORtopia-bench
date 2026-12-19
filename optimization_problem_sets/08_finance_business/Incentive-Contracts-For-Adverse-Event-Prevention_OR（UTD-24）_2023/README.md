# Efficient Resource Allocation Contracts to Reduce Adverse Events

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0508** · 金融与商业

按不良事件调整流量分配与激励支付

## 业务场景

平台持续将访问流量分配给服务提供者。每单位流量都为平台和接收方带来收入。某个提供者发生不利事件时，其流量份额越大，平台承担的损失就越大。提供者可以通过努力降低事件发生频率。平台能观察到事件，却无法直接观察努力程度，因此通过调整未来的流量分配和货币支付来激励提供者。

<!-- scenario-figure:start -->
![按不良事件调整流量分配与激励支付](assets/scene_zh.png)

按不良事件调整流量分配与激励支付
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

可达到的原模型最优收益。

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

单个服务商的对角效用损失覆盖激励系数与流量份额之积，取整数截面。
[原式](mathematical_model.tex#L22-L24) · [公式与正反例](lean/Standard.lean)

固定同一业务流量、支付、充分努力和承诺路径，将事故的带符号跳跃损失 Hᵢⱼ 改用未计即时支付的跳后坐标 kᵢⱼ=Wᵢ⁻−Hᵢⱼ。逐项往返恢复整个矩阵，把跳跃上界转成非负性，保留激励、交叉影响和收益。

实数减法的自反及顺序性质是标量前提；可预测性、初值和承诺保持方程、贴现支付均采用原模型给定的解释。

[L12–30](mathematical_model.tex#L12-L30), [L41–48](mathematical_model.tex#L41-L48), [L52–60](mathematical_model.tex#L52-L60) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0508
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Yong Liang, Peng Sun, Runyu Tang, Chong Zhang (2023). Efficient Resource Allocation Contracts to Reduce Adverse Events. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2022.2322) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

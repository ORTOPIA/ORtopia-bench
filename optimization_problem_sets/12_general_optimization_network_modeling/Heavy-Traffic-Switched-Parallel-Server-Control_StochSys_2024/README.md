# Asymptotic Optimality of Switched Control Policies in a Simple Parallel Server System Under an Extended Heavy Traffic Condition

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0505** · 通用优化与网络建模

重负荷下的两类客户与两台服务器调度

## 业务场景

顾客分为两类，到达后等待服务，完成一次服务即离开系统。两台服务台都能服务任一类顾客。控制者根据已经观察到的到达和服务完成情况，分配每台服务台的时间。顾客从进入系统到离开为止都产生本类的持有成本，其中包括正在接受服务的时间。

<!-- scenario-figure:start -->
![重负荷下的两类客户与两台服务器调度](assets/scene_zh.png)

重负荷下的两类客户与两台服务器调度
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

有限服务器队列策略成本区间。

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

初始为空的一个客户类，在同一时点核对两台服务台的离开人数、到达人数与系统中的人数。
[原式](mathematical_model.tex#L32) · [公式与正反例](lean/Standard.lean)

用各自服务时钟上的潜在完工数消去四条离开过程，保留每类人数、服务台空闲、依赖已观测离开的信息条件和同一折现成本。

对同一概率空间、时钟、路径限制和折现评价泛函成立；该步骤不证明切换阈值的渐近最优性。

[L5–18](mathematical_model.tex#L5-L18), [L21–55](mathematical_model.tex#L21-L55) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0505
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Rami Atar, Eyal Castiel, Martin I. Reiman (2024). Asymptotic Optimality of Switched Control Policies in a Simple Parallel Server System Under an Extended Heavy Traffic Condition. *Stochastic Systems*. [DOI](https://doi.org/10.1287/stsy.2022.0022) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## 真实数据实例

[查看实测字段、建模假设、解与独立核验](empirical_data/empirical_01/README.md)

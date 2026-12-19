# 不确定订单下的预测接送路径规划

[English](README.md) · **简体中文**

**P0484** · 公交与共享出行运营

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

乘客来电时，从车辆实际位置出发更新站序，为新乘客先排上车、再排下车。预测中的相同来电历史共用同一决定，下一通实际来电触发重新规划。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

城市预约接送车辆正在执行上一轮路线，一通新电话到达调度中心。调度员先查明每辆车此刻在哪里、载着谁、还欠乘客哪些停靠，再选定一辆车，把新乘客的上车站和下车站插入余下行程。原乘客仍由原车服务，未完成站点保留相对顺序。调度员既要考虑改线会让车上的人多坐多久，也要考虑下一通电话到来时还有哪些接送选择。当下只向司机下发本轮路线，预测中的来电要等实际收到后才落实相应安排。

每次下发路线时，调度员都为全车队尚待完成的服务留下一份计价记录，单位是乘客分钟。每段行程按出发时车上的人数乘以该段时长计费。每个上车站另计从本轮下发路线到该站服务完毕、预计发车的全部经过时间。沿每种可能的来电历史，将相邻两份记录相减，保留正负号，再按发生概率求和并最小化。2015年论文按起讫分区估计需求，其两小时实验在约81平方公里的区域内使用九辆四座车。十个冻结算例使用合成来电历史，每车一座，每位乘客占一个座位，车辆沿直线以每小时20公里行驶，站点作业延误为零。一般问题的车队规模、容量、服务区域和需求分布由实例给定。（Muñoz-Carpintero 等，2015，§§2.1–2.2、4.1、4.4。）

在 small_01 中，第 25 次来电发生在第 91 分钟。三辆空车分别位于公里点 4、13 和 21，已承诺将 P1 从 5 送到 9、P2 从 14 送到 22、P3 从 22 送到 26。新来电的 P4 要从 35 到 32。原来三条路线的费用分别为 15、27 和 15 乘客分钟。

下一通电话在第 99 分钟到达。有四分之三的概率是 P5 要从 12 到 45，有四分之一的概率是 P6 要从 26 到 20。在每条分支上，从当前派车的行驶计划推进到实际来电时刻，再插入新乘客。比较连续下发计划的车队总费用，并按分支概率计算预期增量。论文运行实验另行衡量一段时间内的实际服务表现。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `family`, `scope`, `pricing`, `encoding`, `dimensions`, `applied_action`, `baseline_routes`, `policy`, `physical_transitions`, `stage_trace`, `objective_certificate`, `printed_operator_diagnostic`, `Bellman_postorder_trace`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

本题采用每次下发路线的起算时刻、顺序累积行驶时间、停站后的载客量及参考文献定义的上车指示量。校验器在场景树上用精确分数枚举满足容量的接送插入，逐阶段回放所报策略及费用增量，检查累计费用等于根节点的全局下界。

运行依赖包括 Python standard library

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

两辆出租车连续处理 20 次潜在呼叫。不同需求历史改变两辆车的当前位置和后续调度。原动态规划在每个有正概率的历史上输出接客车辆，独立检查器回放派车与接送次序并核对成本。每例至少有 1,048,575 个直接决策变量。

<!-- benchmark:paper-citation:start -->
## 论文来源

Diego Muñoz-Carpintero, Doris Sáez, Cristián E. Cortés, Alfredo Núñez (2015). A Methodology Based on Evolutionary Algorithms to Solve a Dynamic Pickup and Delivery Problem Under a Hybrid Predictive Control Approach. *Transportation Science*. [DOI](https://doi.org/10.1287/trsc.2014.0569) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

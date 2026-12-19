# 移动包裹柜的行程、停靠点与服务时间

[English](README.md) · **简体中文**

**P0494** · 货运与配送调度

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

居民到可达停靠点取件。调度员确定停靠点、移动车辆和服务时刻，安排回仓补货，并权衡启用车辆、行驶和偏离时间窗的费用。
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

两个场景都先确定停车点。运营方在满足客户步行距离上限和包裹柜服务半径的前提下，选出最少的停车点，再在该点数下使客户停留位置到所属停车点的距离平方和最小。随后取客户时间窗与停车允许时段的交集，按服务时长划分任务。本次发布的实例中，每个停车点恰有一个任务。调度时使用已确定的停车点和各任务给定的包裹量。

用单格包裹柜服务 24 名客户（`large_02`）。调度员可从六台候选柜中派柜，启用数量受车队上限约束。发布版将原先的零包裹量修正为三个任务各一件，每台柜一趟只能服务一个任务。调度员要决定是多启用包裹柜，还是让同一台柜在相邻任务之间回仓补货。本例对每台启用柜的固定费用赋权 4，对每段有向行程的费用赋权 2，对每个任务提前或延迟开始服务的时间赋权 2。

为唯一可用的包裹柜排班（`large_03`）。面对 16 名客户，调度员只有容量为 16 的 1 号柜可用，需要确定访问顺序、开始服务的时刻，以及在哪两次服务之间回仓补货。包裹柜从时刻零在仓库待发，可以等待，完成当前服务后才能继续行驶，到仓后才能开始下一趟。最后一趟的回仓路程同样计费。启用费用、有向行程费用和服务开始时间偏差的权重依次为 4、3、5。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `input_sha256`, `location_and_tasks`, `location_certificate`, `objective`, `ticks_per_minute`, `horizon_ticks`, `reachable_task_subsets`, `timing_frontiers`, `transitions`, `routes`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

批准的模型为每次访问设置独立时钟，逐段计有向费用、每趟限制货量，并按任务实际开始时间计算偏差。校验器从输入重新求最少停车点并构造任务窗，逐段复验所报路线、装载与费用，再用独立的连续时间 Gurobi 混合整数模型检验动态规划的全局值。

运行依赖包括 numpy, gurobipy

本题依赖安装命令为 `python -m pip install -r solver_code/source/requirements.txt`.

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


三个大实例的同一条道路上分别有 501、503 和 505 个停车点，每个停车点覆盖两名顾客。两辆候选移动快递柜车共用一个补货车场，容量有限，路线须考虑中途回库、停车时间窗和车辆固定费。按车辆、不同停车点有序对及是否中途回库计算，行驶变量及各自的时间约束均分别至少为 1,002,000、1,010,024 和 1,018,080 个。按时间顺序的动态规划构造行程，独立检查器重放访问、载重和时间约束，并由每段路的必要往返次数复核最优值。

<!-- benchmark:paper-citation:start -->
## 论文来源

Liu, Ye, Escribano-Macias, Feng (2023). Route Planning for Last-Mile Deliveries Using Mobile Parcel Lockers: A Hybrid Q-Learning Network Approach. *Transportation Research Part E*. [DOI](https://doi.org/10.1016/j.tre.2023.103234) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

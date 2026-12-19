<a name="english"></a>

# Route Planning for Last-Mile Deliveries Using Mobile Parcel Lockers: A Hybrid Q-Learning Network Approach

[English](#english) · [简体中文](#chinese)

**P0494** · Warehousing, Logistics and Supply Chains

Time-feasible routes and stops for mobile parcel lockers

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Customers collect parcels at accessible stops. The dispatcher chooses stops, assigns mobile lockers and schedules depot returns, balancing vehicle, travel and time-window costs.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

In both scenarios, the operator first chooses the fewest parking sites that meet customers’ walking limits and the locker service radius. Among clusterings with that many sites, it minimizes the sum of squared walking distances. It then intersects customer and parking windows and divides the resulting availability into service tasks. On the released instances this gives one task per site. Dispatch uses those fixed sites and the parcel quantity supplied for each task.

Serving 24 customers with one compartment per locker (`large_02`). The dispatcher can draw from six lockers, subject to the fleet limit. The released input assigns one parcel to each of three tasks, replacing the old zero quantities. A locker can therefore serve just one task per round. The dispatcher must decide whether to pay to activate additional lockers or send one locker back to the depot between visits. The case weights each used locker’s fixed charge by 4, the cost of every directed leg by 2, and each task’s early or late service-start deviation by 2.

Scheduling the only available locker (`large_03`). For 16 customers, the dispatcher has locker 1 with capacity 16. The decisions are the order of site visits, when to start service, and where in the sequence to return for another load. The locker starts at the depot at time zero, can wait, completes service before traveling, and can begin another round only after it reaches the depot. Its final return also incurs travel cost. The weights are 4 for activation, 3 for directed travel cost, and 5 for service-start deviation.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `input_sha256`, `location_and_tasks`, `location_certificate`, `objective`, `ticks_per_minute`, `horizon_ticks`, `reachable_task_subsets`, `timing_frontiers`, `transitions`, `routes`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The approved model uses visit-specific clocks, directed travel costs, per-round cargo capacity, and a penalty on each served task’s actual start. The checker independently derives minimum covering sites and task windows, replays submitted visits, loads and costs, and cross-checks the exact dynamic-program optimum with an independently implemented continuous-time Gurobi MILP.

Runtime requirements include numpy, gurobipy

Install this problem’s dependencies with `python -m pip install -r solver_code/source/requirements.txt`.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


The three large instances place 501, 503 and 505 parking sites on one road, with two customers at each site. Two mobile parcel locker vehicles share a depot. Their routes accommodate reloads, capacity, service windows and fixed vehicle costs. Counting each vehicle, ordered distinct site pair and direct or depot-reload option gives at least 1,002,000, 1,010,024 and 1,018,080 route variables, respectively, and one temporal implication per variable. A chronological dynamic program builds the route. The independent checker replays visits, loads and timing and derives the optimal value from necessary road crossings.

<!-- benchmark:paper-citation:start -->
## Paper reference

Liu, Ye, Escribano-Macias, Feng (2023). Route Planning for Last-Mile Deliveries Using Mobile Parcel Lockers: A Hybrid Q-Learning Network Approach. *Transportation Research Part E*. [DOI](https://doi.org/10.1016/j.tre.2023.103234) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Route Planning for Last-Mile Deliveries Using Mobile Parcel Lockers: A Hybrid Q-Learning Network Approach

[English](#english) · [简体中文](#chinese)

**P0494** · 仓储、物流、供应链

移动包裹柜的行程、停靠点与服务时间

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

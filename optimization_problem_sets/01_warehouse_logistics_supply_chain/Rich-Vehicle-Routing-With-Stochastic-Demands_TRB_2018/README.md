<a name="english"></a>

# A Unified Framework for Rich Routing Problems with Stochastic Demands

[English](#english) · [简体中文](#chinese)

**P0497** · Warehousing, Logistics and Supply Chains

Stochastic waste collection inventory-routing problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Before waste volumes are known, the planner selects service dates, post-collection free space and vehicle routes, balancing regular routing, overflow and emergency-trip costs.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/7](assets/mathematical_model/page-01.svg)

![Mathematical model 2/7](assets/mathematical_model/page-02.svg)

![Mathematical model 3/7](assets/mathematical_model/page-03.svg)

![Mathematical model 4/7](assets/mathematical_model/page-04.svg)

![Mathematical model 5/7](assets/mathematical_model/page-05.svg)

![Mathematical model 6/7](assets/mathematical_model/page-06.svg)

![Mathematical model 7/7](assets/mathematical_model/page-07.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A collection operator must decide when to visit its containers, how much waste to plan to remove, which truck will visit each site and when service can start. A collection delivers empty space. Waste deposited afterward uses that space. A large collection today can prevent tomorrow's overflow, but it also uses more of today's truck capacity. The operator chooses the regular plan for the whole horizon before observing the deposits.

Each container has measured initial empty space, a capacity, permitted visit calendars, a finite list of empty-space targets and a generation forecast with an error distribution. Choose one calendar per container and one target at each regular visit. At most one truck can serve a container in a period. Its planned pickup is the target less expected space before collection. Update expected space after service by subtracting that period's forecast. It must remain nonnegative through the morning after the last planned service day. If actual space exceeds the regular target, the model discards the excess space in its inventory accounting. If there is an overflow and no regular collection that day, an emergency collection restores space to capacity.

The trucks have known capacities, permitted start and end depots, access restrictions, directed distances and travel times, service durations, start windows and maximum tour durations. A truck may end at a different depot. Successive destination and origin choices must have a depot in common. An unavailable truck must have a permitted pair of endpoints at zero directed distance. Respect flow at containers and disposal sites, carry the depot arrival into the next applicable departure and allow early arrivals to wait. Repeated visits to a facility can use separate node copies. Expected cumulative pickups must fit the truck at every container. Unloading clears the recorded load and the truck must reach its destination with zero recorded load. Daily and whole-horizon workload bounds are retained. Facilities can receive the waste without an inventory limit.

Minimize the sum of three costs. Pay for truck deployment, distance driven and elapsed tour time. Charge each overflow according to its probability, adding the emergency fee only when regular service is absent. Include the initial state and the first state after the horizon. For each disposal-delimited trip, charge the probability that its realized total strictly exceeds truck capacity, multiplied by the average priced round trip from its containers to their nearest disposal facility and by the specified risk multiplier. For this last calculation the paper uses identical independent forecast errors. Its stock-out calculation can use the joint forecast law. The model prices recourse within the advance plan and omits some later cost reductions that an actual emergency collection can bring.

In the ten supplied cases a single truck operates on two days, travelling from A to B and then from B to A. Every container must be served both days. At each visit choose its low or high target. Every day admits one trip containing all containers followed by one disposal copy. This follows from positive pickups, the empty destination and the time needed to unload twice. Test every feasible order and copy against access, travel, service windows and shift length, and test both daily expected loads. Independent deposits differ from forecast by two units in either direction with equal probabilities. A low first-day target gives the container a one-half probability of overflow the next morning. A high target prevents that overflow. Either final target covers the largest possible last-day deposit. The first trip's load is known, while the second trip's load includes one preceding-day error per container.

The end of day two has an arrival at A and no subsequent tour in the horizon. The file accepts that arrival with an equal cost-free boundary count, a zero admissible terminal load and zero regular visits after the horizon. The article's repair operator connects to the next actual available tour. Its printed last-period continuity equation needs this boundary annotation to be executable. The task is to return routes, times and target levels attaining the minimum modeled total cost, with expected inventories and loads that support the plan.

Submit the daily routes and inventory targets for both days. Report the expected objective split into planned routing, overflow and emergency-trip charges. Use all named disposal copies when checking competing tours and the given demand law when checking the risk terms.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective_value`, `objective_exact`, `lower_bound`, `upper_bound`, `lower_bound_exact`, `upper_bound_exact`, `components_exact`, `actions`, `certificate`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

For two-day, single-truck stochastic waste collection, check both depot changes, period-specific route timing, capacity, inventory targets, and the expected routing, overflow and emergency-trip costs. Exhaustively evaluate all feasible named tours and discrete inventory choices over these generated inputs; confirm matching global objective bounds.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


The three large cases have 706, 708 and 710 collection points, one dump and two depot endpoints in one municipal network. One vehicle serves two consecutive days. First-day inventory and random shocks affect second-day load and overcapacity risk. Each ordered pair of distinct nodes has a routing variable and a time-propagation inequality in each period. The model therefore has at least 1,003,944, 1,009,620 and 1,015,312 variables and as many constraints, respectively. The original routing and inventory dynamic programs exploit the road groups. The independent checker replays every time inequality and recomputes the stochastic objective.

<!-- benchmark:paper-citation:start -->
## Paper reference

Iliya Markov, Michel Bierlaire, Jean-François Cordeau, Yousef Maknoon, Sacha Varone (2018). A Unified Framework for Rich Routing Problems with Stochastic Demands. *Transportation Research Part B*. [DOI](https://doi.org/10.1016/j.trb.2018.05.015) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# A Unified Framework for Rich Routing Problems with Stochastic Demands

[English](#english) · [简体中文](#chinese)

**P0497** · 仓储、物流、供应链

随机废物产生量下的清运库存路径问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

规划者在垃圾量揭示前选定清运日期、各容器收运后的空余容量及车辆线路，权衡常规行车、溢出和应急清运费用。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 8 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 8 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 8 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 8 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 8 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 8 页](assets/mathematical_model_zh/page-06.svg)

![数学模型，第 7 页，共 8 页](assets/mathematical_model_zh/page-07.svg)

![数学模型，第 8 页，共 8 页](assets/mathematical_model_zh/page-08.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

清运运营方要决定各容器在哪些日期清运、计划清走多少废物、由哪辆车服务，以及何时开始作业。清运相当于给容器补充剩余空间，随后产生的废物再占用这些空间。今天多清运一些，可以降低明早满溢的风险，也会占用今天的车辆容量。运营方在观测各期实际废物量之前确定整个规划期的常规方案。

每个容器都有实测初始剩余空间、容量、允许的访问日程、有限个清运后剩余空间目标，以及废物产生量预测和预测误差分布。为每个容器选择一种日程，每次常规清运选择一个目标。同一时期一个容器至多由一辆车服务。计划清运量等于所选目标减去清运前的期望剩余空间。服务后扣除当期预测产生量，得到下一期期初的期望剩余空间。从下一期直到规划期结束后的第一个早晨，这一数值都必须非负。实际剩余空间已经高于目标时，模型按所选目标记账，舍弃超出部分。发生满溢且当天没有常规清运时，应急清运将剩余空间恢复到容器容量。

每辆车都有给定容量、可选起终车场、可达性限制和最长作业时长。路网给出有向距离和行驶时间，各站点给出服务时长及允许开始作业的时间窗。车辆可以异地收车，相邻时期的候选终点与候选起点必须至少共有一个车场。车辆不可用时，允许的起终点中必须有一对有向距离为零的车场。车辆经过容器和处置设施时保持流量守恒，当前到站车场与下一次适用的发车车场衔接。提前到达可等待。重复使用同一设施可以通过不同节点副本表示。每个容器处的期望累计载荷必须容纳在车内，卸料后累计载荷清零，到达终点车场时也必须为零。模型保留每日工时和整个规划期工作量的界限。处置设施可接收废物，无须跟踪其库存。

目标是使三项费用之和最小。第一项按车辆启用、有向行驶距离和车场间经过的时间计费。第二项按各容器满溢概率计收满溢费，当期没有常规服务时再加应急费，计费范围包括初始状态和规划期后的第一个状态。第三项按每段由卸料分隔的行程计费，将实际累计清运量严格超过车辆容量的概率，乘以该段各容器到最近处置设施往返费用的平均值，再乘以给定的风险费用乘数。论文仅在这第三项的概率计算中要求预测误差独立同分布。满溢概率可采用联合预测分布。该目标为预先排好的路线计入补救费用，并按论文的假设略去应急清运对某些后续费用的降低作用。

十个给定算例均由一辆车连续作业两天，首日从 A 到 B，次日从 B 到 A。每个容器每天都必须服务一次，每次可选低档或高档目标。清运量严格为正，车辆须空载收车，而两次卸料所需的时间已超过每日上限，因此每天的可行路线都先经过全部容器，再经一个处置节点副本抵达车场。所有顺序和副本都可参与选择，但须满足可达性、行驶时间、服务窗及工时要求，两天的期望载荷也都必须合规。各容器各天的实际废物量独立地比预测量多两个或少两个单位，两种情形等可能。首日选低档时，次晨满溢概率为二分之一；选高档时为零。末日两个档位都足以容纳当天可能产生的最大废物量。首日载荷确定，次日载荷则包含每个容器的一项首日误差。

第二天在 A 收车后，规划期内已经没有后续车次。输入用一个等于最终到达数、且不计费的边界数量承接这次到达，允许终端载荷取零，并把期外常规访问数定为零。论文的修复算子只向实际存在的下一可用车次传递车场，印刷公式对最后一期的衔接仍需注明边界。所求方案需给出费用最小的路线、服务时间和清运目标，以及与之相符的期望库存和载荷。

提交两天各自的路线和库存目标，并分别报告计划路线、溢出和应急行程三项期望成本。比较可行路线时应纳入所有具名处置点副本，核算风险费用时使用所给需求分布。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `objective_value`, `objective_exact`, `lower_bound`, `upper_bound`, `lower_bound_exact`, `upper_bound_exact`, `components_exact`, `actions`, `certificate`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

核验随机垃圾清运中的两天路线、车辆容量、清运后库存及分项成本。对给定输入枚举可行路线和离散库存选择，核对最优上下界。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


三个大实例分别在同一个市政收运网络中设置 706、708 和 710 个垃圾收集点、一处倾倒点以及起止车场。同一辆车连续运行两天，第一天留下的库存和随机冲击决定第二天的负载和超容风险。原模型每个时期为每个有向节点对定义行驶变量和时间传递约束，三例变量和约束均分别至少为 1,003,944、1,009,620 和 1,015,312 个。求解器在分组道路上用动态规划求解路线和库存决策，独立校验逐条检查时间约束并重新计算随机目标。

<!-- benchmark:paper-citation:start -->
## 论文来源

Iliya Markov, Michel Bierlaire, Jean-François Cordeau, Yousef Maknoon, Sacha Varone (2018). A Unified Framework for Rich Routing Problems with Stochastic Demands. *Transportation Research Part B*. [DOI](https://doi.org/10.1016/j.trb.2018.05.015) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

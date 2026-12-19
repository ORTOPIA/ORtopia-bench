<a name="english"></a>

# Online predictive connected and automated eco-driving on signalized arterials considering traffic control devices and road geometry constraints under uncertain traffic conditions

[English](#english) · [简体中文](#chinese)

**P0477** · Road Planning and Vehicle Control

Predictive eco-driving on a signalized arterial

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

A connected following vehicle uses signal timing and information on the lead vehicle to plan its acceleration. The eco-driving plan accounts for uncertain future lead-vehicle positions, safe spacing, and driving limits.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/5](assets/mathematical_model/page-01.svg)

![Mathematical model 2/5](assets/mathematical_model/page-02.svg)

![Mathematical model 3/5](assets/mathematical_model/page-03.svg)

![Mathematical model 4/5](assets/mathematical_model/page-04.svg)

![Mathematical model 5/5](assets/mathematical_model/page-05.svg)

The [compilable LaTeX](assets/mathematical_model/compilable_model.tex) adjusts row delimiters for typesetting. The linked source above preserves the reviewed formula file.

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A vehicle with Level 2 path-following automation approaches a signal behind another vehicle. Its controller knows the route and road geometry, observes its own rear-bumper position and speed, receives preceding-vehicle information through V2V communication, and receives signal timing through V2I communication. The paper assumes these messages arrive within communication range without delay or loss. The future motion of the preceding vehicle is uncertain. A separate eco-driving policy supplies reference trajectories for the predicted driving conditions.

At control step k, the controller chooses an acceleration for each prediction stage from k through T = k + PH(k). It plans around two distances. During the supplied red interval, its position must leave the jam-spacing clearance behind the predicted preceding vehicle. At every stage it must also leave room for the minimum time headway at its own speed. Each clearance includes an uncertainty allowance computed from the corresponding predicted position variance. Acceleration has lower and upper bounds, and speed has an upper limit. The acceleration at T determines one further state at T+1. The first acceleration is the command available for the current MPC update.

The planning criterion comes from tracking the preceding vehicle and the eco-driving reference under uncertain joint driving states, with an acceleration term in the underlying cost. The executable model minimizes the paper’s final relaxed moment-dual objective. Its state and acceleration lifts can both be zero, even along a moving trajectory. This matters when interpreting its cost as an eco-driving criterion. The published cross term also has incompatible dimensions. Expanding the two tracking residuals specifies how the two-component vehicle state enters the corrected four-component column, including at T.

In small_01, the observed position and speed are (22, 9) at k = 10. With PH(k) = 14, the controller plans 15 accelerations at stages 10 through 24. The red interval [33/2, 18] requires red-light clearance at stages 17 and 18. Headway clearance applies at every stage, and the final acceleration produces state 25.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `input_sha256`, `case`, `stages`, `model`, `global_optimum_proved`, `free_control_indices_zero_based`, `lower_bound_control_indices_zero_based`, `upper_bound_control_indices_zero_based`, `terminal_control`, `root_center_decimal_rationals`, `root_box_radius`, `rigorous_local_contraction_bound`, `rigorous_center_newton_bound`, `minimum_secondary_ellipsoid_margin`, `objective_interval`, `exact_definition`, `attained_primal`, `lower_proof`, `root_validation`, `instance_id`, `status`, `native_instance_id`, `selected_model`, `verified_objective_bounds`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The released relaxation reconstructs the cross block in the paper’s final SDP from the Eq. (40) squared residual. For each submitted active set and isolated root, the checker rebuilds stage moments, five PSD blocks per stage, red/headway clearance and all bound signs. It encloses the objective with outward interval arithmetic and propagates the submitted bounded terminal control to its successor.

Runtime requirements include clarabel, numpy, scipy, sympy, mpmath

Install this problem’s dependencies with `python -m pip install -r solver_code/source/requirements.txt`.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

One vehicle traverses a signalized arterial on a 1/1024-second grid. Acceleration is chosen at each stage and determines subsequent speed and position. The solver evaluates the robust moment constraints through exact support functions and verifies optimality, headway and signal clearance over the whole horizon. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,001 and 1,000,002, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

Shuaidong Zhao, Kuilin Zhang (2021). Online predictive connected and automated eco-driving on signalized arterials considering traffic control devices and road geometry constraints under uncertain traffic conditions. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2020.12.009) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Online predictive connected and automated eco-driving on signalized arterials considering traffic control devices and road geometry constraints under uncertain traffic conditions

[English](#english) · [简体中文](#chinese)

**P0477** · 道路规划与车辆控制

信号控制干道上的预测节能驾驶

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

联网跟车利用信号配时以及前车运动信息规划加速度。前车未来位置存在不确定性，节能驾驶需同时考虑安全间距和行驶限制。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 5 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 5 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 5 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 5 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 5 页](assets/mathematical_model_zh/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

一辆具备 L2 级路径跟随自动化能力的汽车在前车后方驶向信号交叉口。控制器掌握既定路线和道路几何信息，观测本车后保险杠的纵向位置与车速，通过车车通信获取前车信息，通过车路通信获取信号配时。论文假设车辆在通信范围内接收信息时没有延迟或丢包。前车未来的运动具有不确定性。独立的生态驾驶策略为各种预测行驶条件提供参考轨迹。

在控制时刻 k，控制器为从 k 到 T = k + PH(k) 的每个预测阶段选择加速度，并考虑两种间距要求。在给定的红灯区间内，本车位置与预测前车位置之间必须留出拥堵停车间距。每个阶段还须按本车速度留出最小安全时距所需的距离。两种要求各自使用相应的前车位置预测方差计算安全余量。加速度有上下界，车速有上界。T 时刻的加速度还决定 T+1 时刻的状态。本次滚动决策可采用的控制指令是序列中的第一个加速度。

规划准则来自联合行驶状态不确定时的前车跟踪与生态驾驶参考跟踪，原始代价也考虑加速度。可执行模型最小化论文最终松弛后的矩对偶目标。即使车辆沿轨迹行驶，状态和加速度对应的提升变量也可以同时取零，因此解释其生态驾驶代价时需要考虑这一松弛。原文交叉项还存在维数冲突。展开两个跟踪残差，可以确定二维车辆状态如何进入修正后的四维列向量，这一处理也适用于 T 时刻。

在 small_01 中，阶段 k = 10 的观测位置和速度为 (22, 9)。预测长度 PH(k) = 14，控制器为阶段 10 至 24 规划 15 个加速度。红灯区间为 [33/2, 18]，阶段 17 和 18 需要满足红灯间距。每个阶段都需要满足安全时距，最后一个加速度产生阶段 25 的状态。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`input_sha256`, `case`, `stages`, `model`, `global_optimum_proved`, `free_control_indices_zero_based`, `lower_bound_control_indices_zero_based`, `upper_bound_control_indices_zero_based`, `terminal_control`, `root_center_decimal_rationals`, `root_box_radius`, `rigorous_local_contraction_bound`, `rigorous_center_newton_bound`, `minimum_secondary_ellipsoid_margin`, `objective_interval`, `exact_definition`, `attained_primal`, `lower_proof`, `root_validation`, `instance_id`, `status`, `native_instance_id`, `selected_model`, `verified_objective_bounds`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

本题在论文最终松弛 SDP 中按式（40）的平方残差重建交叉块。校验器按所报活跃集和根区间逐阶段重建经验矩、五个半正定块、红灯与安全间距约束及各边界梯度，用向外舍入的区间验证目标，并按所报末端控制推算后继状态。

运行依赖包括 clarabel, numpy, scipy, sympy, mpmath

本题依赖安装命令为 `python -m pip install -r solver_code/source/requirements.txt`.

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

同一辆车按 1/1024 秒的步长通过信号路段。每个预测阶段的加速度可选，位置与速度随之更新。求解器逐阶段计算鲁棒矩约束的精确支持函数，并利用全时域一阶证书核对最优性、红灯及跟车安全。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,000、1,000,001、1,000,002 个。

<!-- benchmark:paper-citation:start -->
## 论文来源

Shuaidong Zhao, Kuilin Zhang (2021). Online predictive connected and automated eco-driving on signalized arterials considering traffic control devices and road geometry constraints under uncertain traffic conditions. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2020.12.009) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

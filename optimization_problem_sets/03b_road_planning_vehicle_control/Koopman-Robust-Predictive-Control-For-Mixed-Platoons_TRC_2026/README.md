<a name="english"></a>

# Robust Nonlinear Data-Driven Predictive Control for Mixed Vehicle Platoons via Koopman Operator and Reachability Analysis

[English](#english) · [简体中文](#chinese)

**P0480** · Road Planning and Vehicle Control

Single-horizon interval predictive control for a mixed platoon

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The external lead vehicle’s speed acts as a disturbance. Historical gap and speed data bound the reachable states. The controller plans acceleration for the one controlled vehicle and applies the first step.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/6](assets/mathematical_model/page-01.svg)

![Mathematical model 2/6](assets/mathematical_model/page-02.svg)

![Mathematical model 3/6](assets/mathematical_model/page-03.svg)

![Mathematical model 4/6](assets/mathematical_model/page-04.svg)

![Mathematical model 5/6](assets/mathematical_model/page-05.svg)

![Mathematical model 6/6](assets/mathematical_model/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A cloud controller can send a longitudinal acceleration command to one vehicle. That vehicle is connected and automated, follows a head vehicle, and leads a line of human-driven vehicles. The controller receives two measurements for each platoon vehicle, in order from front to rear. The first is the signed spacing, calculated as the immediate predecessor’s longitudinal position minus the vehicle’s own position. The second is the vehicle’s speed. The head vehicle is outside the platoon. Its measured speed supplies the external disturbance.

## What the controller must decide

At the current measurement time, the controller plans a signed acceleration for every step of a finite horizon and selects a complete predicted physical state at the end of every step. It minimizes the sum, over all steps, of weighted squared spacing errors, speed errors and accelerations. Each vehicle has its own spacing and speed targets, held fixed for this horizon. Spacing and speed have separate weights. Moving one vehicle toward the rear multiplies both tracking weights by the same factor, greater than zero and at most one. All vehicles share one allowable spacing deviation and one allowable speed deviation.

## How uncertainty changes the decision

Offline, persistently exciting histories of specified accelerations, head speeds and additive control-channel perturbations are paired with measured platoon states. Physical noise is bounded and unobserved. An encoder retains the measured coordinates and appends features that help represent nonlinear behavior. Successive samples and bounded error histories determine two sets of matrices. One advances the lifted state. The other projects it back to spacings and speeds. Those sets, the encoder and the error bounds are fixed before planning begins.

The measured state supplies both the starting physical state and its one-point reachable set. The paper leaves the lifted starting set implicit. On the supplied inputs, applying the fixed encoder to the measurement gives its unique lifted starting point. At each step the controller holds the proposed signed command at **one value**. It propagates every combination of previous lifted point, head speed, control-channel perturbation, prediction matrix and lifted error. The head-speed interval is centered on the current reading and the perturbation interval on zero. Their respective magnitude bounds supply the radii. The controller then projects every possible new lifted point with every allowed projection matrix and projection error. The new lifted set carries the uncertainty into the next step.

For each physical coordinate, subtracting its interval halfwidth from its signed center gives the lower endpoint. Adding the halfwidth gives the upper endpoint. At every step the whole box must fit within the target deviations, the state chosen for tracking must lie between both endpoints in every coordinate, and the acceleration must respect both signed limits. Thus a command can make a target attainable in the optimization by moving or widening an interval, but widening the interval also uses up the allowable deviation.

## A one-step decision

The three small inputs have one automated vehicle, 16 human-driven followers and a three-step horizon. The four medium inputs and three large inputs have one automated vehicle and two human-driven followers, with two and three prediction steps respectively. Their supplied encoder adds the absolute value of the first spacing. Their data give exact propagated boxes after the prediction and projection errors are added. The first-spacing center moves by two thirds of the **signed** command. The command’s magnitude affects the current and later widths.

For each input, return the horizon controls and states, the first control, its stage costs and a global lower bound. The online controller applies the first control and then measures the state again. The supplied record covers one horizon optimization.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

Solve the finite-horizon problem in equation (50) using the Koopman lifting, the matrix sets from offline identification, and their propagated state intervals. For the synthetic benchmark I001 the independent verifier obtained an objective and a global lower bound of 18. The JRC hybrid case uses measured initial conditions, empirical feature calibration and a synthetic offline identification record. Its original-model feasible cost is 194.623394584 and its global lower bound is 181.274113543. [Hybrid instance and verification](empirical_data/P0480-JRC-HYBRID-RNDDPC/README.md) [I001 solution](data_instances/small/I001/solution.json) · [Independent verification](data_instances/small/I001/original-model-verification.json)

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `u`, `x`, `objective`, `feasible`, `first_input`, `stage_trace`, `sum_weighted_squared_interval_distances`, `status`, `control_set_in_50b`, `certificate`, `active_set_search_trace`, `singleton_saturated_bound_check`, `instance_id`, `online_time_k`, `dimensions`, `initial_physical_set`, `derived_initial_lifted_set`, `reference_each_stage`, `Q_diagonal`, `input_weight`, `admissible_state_lower`, `admissible_state_upper`, `offline_construction`, `historical_whole_U_variant`, `scale_status`, `rational_encoding`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The control singleton in equation (50b) propagates each reachable set. The checker verifies state containment, the horizon cost, and a matching global lower bound; only the first control is applied online.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

One two-period robust prediction controls a single mixed platoon. Each vehicle contributes a spacing and a velocity; all share one control sequence and one data-driven reachable set. The lossless offline encoding gives coordinate j the values +1 and −1 at zero-based times 4j+1 and 4j+3. The three input channels have independent terminal pulses, which give the joint Hankel full row rank. The physical and latent data rows are mutually orthogonal with squared norm 2. The control row has squared norm 3 and the two exogenous rows have squared norm 1. The original identification therefore gives first-component control gain 2/3 and projects all physical coordinates. The full native convex QP retains each coordinate and every original containment and membership inequality. The original active-set certificate supplies an independent exact rational lower bound on the objective.

<!-- benchmark:paper-citation:start -->
## Paper reference

Shuai Li, Jiawei Wang, Kaidi Yang, Qing Xu, Jianqiang Wang, Keqiang Li (2026). Robust Nonlinear Data-Driven Predictive Control for Mixed Vehicle Platoons via Koopman Operator and Reachability Analysis. *Transportation Research Part C: Emerging Technologies*. [DOI](https://doi.org/10.1016/j.trc.2025.105410) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Robust Nonlinear Data-Driven Predictive Control for Mixed Vehicle Platoons via Koopman Operator and Reachability Analysis

[English](#english) · [简体中文](#chinese)

**P0480** · 道路规划与车辆控制

混合车队的单时域区间预测控制

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

外部先导车的速度构成扰动。控制器用历史间距和车速估计可达区间，规划唯一受控自动车的加速度，在当前时刻执行第一步。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 6 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 6 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 6 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 6 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 6 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 6 页](assets/mathematical_model_zh/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

云端控制器只能向一辆车下发纵向加速度指令。这辆网联自动驾驶车跟在先导车之后，后方依次是人工驾驶车辆。控制器按车队从前至后的顺序接收每辆车的两项测量值。第一项是有符号的前车间距，用紧邻前车的纵向位置减去本车的纵向位置得到。第二项是本车车速。先导车不计入车队，其实测速度是外部扰动的测量值。

## 控制器要做的决定

在当前测量时刻，控制器要同时规划有限时域内每一步的有符号加速度，并选定每一步结束时全车队的预测物理状态。目标是使所有阶段的间距误差、车速误差和加速度的加权平方和最小。各车有各自的期望间距和车速，在本次规划中保持固定。间距与车速分别计权。从自动驾驶车向队尾每后移一辆车，这两项跟踪权重就再乘一次相同的折减因子，其值大于零且不超过一。所有车辆共用一个间距偏差限值和一个车速偏差限值。

## 不确定性怎样影响指令选择

离线采集时，预先给定具有持续激励性的加速度、先导车速度和控制通道加性扰动序列，并同步测量车队状态。物理噪声有界，采集时无法直接观测。编码器保留实测坐标，并附加用于描述非线性行为的特征。根据相邻时刻的样本和有界的误差历史，可以构造两个矩阵集合。一个用于推进提升状态，另一个将提升状态投影回间距和车速。在线规划开始时，编码器、矩阵集合和误差界都已固定。

实测状态既是起始物理状态，也是物理初始可达集中的唯一一点。论文没有显式给出提升初始集合。对给定算例，将固定编码器作用于测量点，就得到唯一的提升初始点。每一步都把本步候选指令固定在**一个有符号的取值**上，然后遍历上一步提升集合中的点、先导车速度、控制通道扰动、预测矩阵和提升误差的所有允许组合。先导车速度预测区间以当前读数为中心，控制通道扰动区间以零为中心，各自的幅值上界就是相应区间的半径。对所得的每个提升点，再考虑投影矩阵与投影误差的所有允许组合。下一步继续传播本步的提升集合。

对每个物理坐标，从有符号中心减去区间半宽得到下端点，加上半宽得到上端点。每一步的整个区间盒都必须落在目标允许的偏差范围内。选作跟踪结果的状态必须逐坐标位于两个端点之间，加速度也必须满足正、负两个方向的限值。移动或扩大区间有可能使目标值进入可选范围，但区间越宽，距离允许偏差边界的余量也可能越小。

## 一步规划的结果

三个小实例各含一辆网联自动驾驶车和 16 辆人工驾驶跟车，预测三步。四个中实例和三个大实例均含一辆网联自动驾驶车和两辆人工驾驶跟车，分别预测两步和三步。给定的编码器附加第一个间距的绝对值。在这批数据上，分别加入预测误差和投影误差后，可以精确求出每步预测与投影所得的区间盒。第一个间距的中心按**有符号加速度**的三分之二平移，加速度的绝对值则影响本步及后续各步的区间宽度。

对每个输入，给出预测时域内的控制和状态、首步控制、各步代价以及全局下界。在线控制器只执行首步控制，随后重新测量状态；每个给定实例对应一次时域优化。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

求解论文式 (50) 的有限时域优化问题，使用 Koopman 升维、离线辨识得到的矩阵集合及其传播得到的状态区间。题内合成基准 I001 的目标值与独立验证的全局下界均为 18。JRC 混合标定实例以实测状态为起点，用历史观测估计特征参数，并在仿真中生成离线辨识记录。原模型可行上界为 194.623394584，全局下界为 181.274113543。[混合实例、解与独立验收](empirical_data/P0480-JRC-HYBRID-RNDDPC/README.md)[I001 的解](data_instances/small/I001/solution.json) · [独立验收](data_instances/small/I001/original-model-verification.json)

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`u`, `x`, `objective`, `feasible`, `first_input`, `stage_trace`, `sum_weighted_squared_interval_distances`, `status`, `control_set_in_50b`, `certificate`, `active_set_search_trace`, `singleton_saturated_bound_check`, `instance_id`, `online_time_k`, `dimensions`, `initial_physical_set`, `derived_initial_lifted_set`, `reference_each_stage`, `Q_diagonal`, `input_weight`, `admissible_state_lower`, `admissible_state_upper`, `offline_construction`, `historical_whole_U_variant`, `scale_status`, `rational_encoding`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

按式（50b）以当前决策的单点控制集传播可达集。核验状态包含、时域代价及与之相等的全局下界，在线运行时只执行第一步。

运行依赖包括 Python 3.10+ (standard library)

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

大实例在一个两步预测问题里控制同一混合车队。每辆车有间距和速度两个状态，所有状态共享同一控制输入与数据驱动的可达域。离线记录以脉冲的时间、幅值和坐标存储，可无损还原。第 j 个状态在零基时间 4j+1 和 4j+3 依次取 +1 和 −1，其余时刻为零。三个输入通道各有一个独立末端脉冲，联合 Hankel 矩阵为满行秩。物理状态行和潜变量行正交，平方范数皆为 2；控制通道平方范数为 3，其余两个通道为 1。原辨识方法因此给出首个状态控制系数 2/3，物理投影保留全部间距及速度。完整 Gurobi 凸二次规划为每个物理状态保留可达集成员与包含约束，原活动集方法的有理数下界验证最优目标。

<!-- benchmark:paper-citation:start -->
## 论文来源

Shuai Li, Jiawei Wang, Kaidi Yang, Qing Xu, Jianqiang Wang, Keqiang Li (2026). Robust Nonlinear Data-Driven Predictive Control for Mixed Vehicle Platoons via Koopman Operator and Reachability Analysis. *Transportation Research Part C: Emerging Technologies*. [DOI](https://doi.org/10.1016/j.trc.2025.105410) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

<a name="english"></a>

# String stability under general topologies for CAVs: A coupled sliding surface-based distributed TMPC approach

[English](#english) · [简体中文](#chinese)

**P0482** · Road Planning and Vehicle Control

Distributed tube predictive control of connected platoons

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Each follower receives upstream plans, selects acceleration within tightened state and input bounds, and shares an assumed trajectory downstream. It applies the first planned input with state feedback.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/4](assets/mathematical_model/page-01.svg)

![Mathematical model 2/4](assets/mathematical_model/page-02.svg)

![Mathematical model 3/4](assets/mathematical_model/page-03.svg)

![Mathematical model 4/4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

## The control problem

On a flat, straight road, each follower plans its acceleration using the position and velocity trajectories announced by its in-neighbors. Its desired gap depends on its own speed and time headway. The communication graph is directed and acyclic, with a spanning tree rooted at the virtual leader. The paper neglects delays, packet losses and communication failures. It describes spacing regulation, leader tracking and string stability as control objectives.

At each update, one follower chooses a full sequence of nominal accelerations. Its current nominal state, recorded spacing errors and received trajectories are fixed during this choice. The follower pays for three quantities at each input stage: departure from the coupled sliding surface, acceleration effort and deviation from its own announced state trajectory. Each charge is an unsquared weighted norm. The predicted nominal state follows Euler dynamics and must satisfy the tube-tightened state domain through the terminal point. The input must satisfy the tightened input domain at every input stage. At the endpoint the follower's sliding value must match the scaled assumed sliding value of its nearest in-neighbor. A nonzero terminal spacing error can satisfy this condition.

The printed input tightening subtracts both the feedback image of the deviation tube and a coefficient times the disturbance interval, in the sense of Pontryagin difference. The paper leaves the second coefficient undefined. Its actual control law adds state-deviation feedback to the first planned input. For a general disturbance interval containing nonzero values, reconstructing the tightening requires the missing coefficient or its exact set image.

## The finite drives

The frozen records cover one follower receiving from a constant-speed leader. The disturbance interval contains only zero, so its image is exactly the zero singleton for any compatible coefficient. At every sample the follower computes its actual acceleration and holds that value until the next sample. The actual position therefore includes the half-acceleration-times-squared-period displacement. Nominal prediction and nominal state advancement both retain the paper's Euler position update.

After each solve, the controller shifts the solution and constructs a virtual acceleration from the old assumed terminal states. The drives use displayed equations (16)–(17) to advance the old assumed endpoint. Algorithm 1 prints a different terminal branch using the next update's penultimate assumed state and last optimal input. The two branches copy the same solution into announced indices 0 through H−1, which are the indices used by the next local objective. Their announcements can differ at index H. In these drives that endpoint can affect subsequent virtual accelerations and terminal messages.

The original snapshots covered one horizon. At positive travel speed their fixed road bounds made subsequent horizons infeasible. The repaired generator first constructs a moving witness twice the horizon length, then fixes one physical envelope for the drive and enlarges the deviation tube for the held actual plant. It retains the seeds, prediction lengths, topology, initial states, primitive speeds and weights. The witness provides a basis for choosing bounds. The controller plans afresh at every sample.

Check the applied control, physical trajectory and neighbor messages at every update. For the individual conic planning objective at that update, give a feasible upper bound and a lower bound over all allowable plans. The recorded physical trajectory uses floating-point arithmetic. The bounds address finite local planning windows; claims about infinite-horizon string stability require separate evidence.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

The solver uses Gurobi through `gurobipy`. The independent conic checker uses `clarabel`, `numpy` and `scipy`.

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `steps`, `results`, `actual_final`, `nominal_final`, `terminal_own_message`, `objective`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Finite H-sample closed-loop replay; independently bounded optimum for each local sampled conic controller window and physical/nominal tube, without a joint trajectory objective.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

A follower recovers from a perturbation during cruise. The original feedback law acts on measured position and speed, with a longitudinal input at every stage. Gurobi verifies the control-horizon lower bound, and the public checker verifies the dynamics, input bounds, endpoint and all rolling-window optima. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,100 and 1,000,200, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

Xuan Wang, Hongmao Qin, Yougang Bian, Dezong Zhao, Nan Zheng (2025). String stability under general topologies for CAVs: A coupled sliding surface-based distributed TMPC approach. *Transportation Research Part E: Logistics and Transportation Review*. [DOI](https://doi.org/10.1016/j.tre.2024.103937) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# String stability under general topologies for CAVs: A coupled sliding surface-based distributed TMPC approach

[English](#english) · [简体中文](#chinese)

**P0482** · 道路规划与车辆控制

联网车队的分布式管束预测控制

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

每辆跟随车接收上游发送方的计划，在收紧的状态和输入范围内规划加速度，并向下游通报假设轨迹。每次只执行首个控制量与状态反馈。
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

## 控制问题

在平直道路上，每辆跟随车根据入邻居通报的位置和速度轨迹规划加速度。期望间距取决于本车速度和车头时距。通信图是有向无环图，包含一棵以虚拟领航车为根的有向生成树。论文忽略通信时延、丢包和通信故障，将间距调节、领航车跟踪和串稳定性列为控制目标。

每次更新时，一辆跟随车选择整个预测时域的标称加速度序列。当前标称状态、已记录的间距误差和接收的轨迹在本次求解中固定。每个输入阶段分别计算三项代价，即偏离耦合滑模面的程度、加速度控制代价，以及预测状态偏离本车已通报轨迹的程度。三项均采用未平方的加权范数。标称预测按欧拉方程推进，从起点到终点均须满足管束收紧后的状态约束。各输入阶段均须满足收紧后的输入约束。在终点，本车滑模值必须等于最近入邻居的假设滑模值乘以耦合系数。终端间距误差可以非零。

原文的输入收紧包含两次庞特里亚金差，依次扣除偏差管束的反馈像集和扰动区间的系数像集。论文未定义第二个像集所用的系数。实际控制律将状态偏差反馈加到第一个标称输入上。对于包含非零值的一般扰动区间，重建收紧集合需要补充该系数或其精确像集。

## 有限步行驶实例

冻结记录中的每个实例只有一辆跟随车，接收匀速领航车的信息。扰动区间只包含零，因此任一相容系数都将它映射为只含零的集合。跟随车在采样时计算实际加速度，并保持到下一次采样。实际位置增量因此包含加速度乘以采样周期平方的一半。标称预测和标称状态推进均沿用论文的欧拉位置更新。

每次求解后，控制器移位本次解，并用本次假设轨迹的终端状态构造虚拟加速度。实例采用展示公式（16）和（17），从旧假设轨迹的终点向前推进。算法一所列的另一终端分支使用下一控制时刻的倒数第二个假设状态和该时刻最后一个最优输入。两种分支都将同一组求解结果复制到预告轨迹的第 0 至 H−1 项，下一次局部目标函数使用的正是这些项。两者在第 H 项的预告状态可能不同。在这些实例中，这一端点可以影响后续虚拟加速度和终端消息。

原始快照只覆盖一个预测时域。车辆以正速度向前行驶后，原有的固定道路边界使后续预测不可行。修订后的生成器先构造长度为两倍预测时域的行驶见证轨迹，再为整段行驶固定一组物理边界，并扩大偏差管束以容纳实际输入保持所产生的偏差。随机种子、预测长度、拓扑、初始状态、原始速度和权重均沿用原实例。见证轨迹用于确定边界，控制器在每个采样时刻重新规划。

在每次更新时检查实际控制、物理轨迹和邻车消息，并对这一次局部锥规划的最小值给出可行上界和对全部候选计划有效的下界。物理轨迹按浮点精度记录。证书覆盖有限局部规划窗口；无限时域串稳定性需要单独论证。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

求解器通过 `gurobipy` 调用 Gurobi，独立锥优化检查器使用 `clarabel`、`numpy` 和 `scipy`。

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `steps`, `results`, `actual_final`, `nominal_final`, `terminal_own_message`, `objective`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

重放有限个采样点的闭环轨迹，逐个控制窗口核验锥优化问题的上下界、实际与名义状态及管束约束；整条轨迹没有统一的优化目标。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

一辆跟车在巡航编队中恢复到名义轨迹，原反馈律逐步作用于实测位置与速度。每个时刻都可选择纵向控制。Gurobi 在完整控制时域验证目标下界，公开检查器复核动力学、输入界、终点和每个滑动窗口的最优性。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,000、1,000,100、1,000,200 个。

<!-- benchmark:paper-citation:start -->
## 论文来源

Xuan Wang, Hongmao Qin, Yougang Bian, Dezong Zhao, Nan Zheng (2025). String stability under general topologies for CAVs: A coupled sliding surface-based distributed TMPC approach. *Transportation Research Part E: Logistics and Transportation Review*. [DOI](https://doi.org/10.1016/j.tre.2024.103937) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

<a name="english"></a>

# Multi-level condition-based maintenance planning for railway infrastructures – A scenario-based chance-constrained approach

[English](#english) · [简体中文](#chinese)

**P0478** · Aviation, Railways and Maritime Ports

Strategic and operational maintenance of railway components

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Track inspections inform strategic intervention timing, track possession windows, and machine work segments. These decisions are coordinated across levels using crew capacity, deterioration scenarios, and inspection feedback.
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

A railway infrastructure manager must decide which components to maintain, when to take possession of the track, and which stretches a machine can treat during each possession. Inspections give a position and a severity for each basic unit of track. A larger severity means worse condition. Component-level forecasts support the maintenance decision, while the individual unit measurements determine where the machine works.

At each planning step, the manager chooses intervention times to minimize expected future condition deviation and maintenance expenditure. The plan must satisfy a joint reliability requirement over the prediction horizon and respect the timing rules. Only interventions due now trigger track access. For each such intervention type, the possession planner buys enough productive time at the applicable disruption rates, allowing for setup. Within each active possession, the machine planner chooses separated stretches that cover severe eligible units and fit the time available for working, switching and travel. If the value of the work left over justifies additional time, the planner revises the possession request. The units actually covered receive treatment. Their new measurements, together with those of untreated units, determine the next component-level plan.

Each synthetic case covers two days of strategic planning, possession allocation, machine operation and feedback. Assess each decision at its realized stage inputs. The Eindhoven–Weert application reported in the paper has its own data.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `days`, `completed_days`, `lower_call_count`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Source high-level policies certified by independent meet-in-the-middle enumeration, with possession, cluster and feedback checks on both days.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


A continuous rail line has 1,000,000, 1,000,001 or 1,000,002 components. Each has a six-step forecast under two persistent deterioration modes. The initial maintenance selection shares three crew slots and one system-wide chance constraint. The solver checks the strategic selection, field work and evolving condition. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,001 and 1,000,002, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

Zhou Su, Ali Jamshidi, Alfredo Núñez, Simone Baldi, Bart De Schutter (2017). Multi-level condition-based maintenance planning for railway infrastructures – A scenario-based chance-constrained approach. *Transportation Research Part C: Emerging Technologies*. [DOI](https://doi.org/10.1016/j.trc.2017.08.018) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Multi-level condition-based maintenance planning for railway infrastructures – A scenario-based chance-constrained approach

[English](#english) · [简体中文](#chinese)

**P0478** · 民航、铁路与海运港口

铁路构件的长期养护规划与作业安排

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

轨道状态检测为长期养护时机、封锁窗口和机械作业区段的选择提供依据。各层结合班组能力、劣化情景及检测反馈协调维修。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

铁路基础设施管理者需要决定哪些区段构件应当养护、何时安排线路封锁，以及养护机械能在每个封锁时段内处理哪些连续区间。巡检为每个轨道基本单元提供位置和病害严重度，数值越大表示状态越差。管理者用构件层面的预测制定养护计划，再依据各基本单元的实测值确定机械作业位置。

在每个规划步，管理者选择干预时刻，使预测期内的期望状态偏差和养护支出之和最小。计划须达到整个预测期的联合可靠性要求，并满足时刻约束。只有本步到期的干预才触发封锁安排。对于每一种到期的干预，封锁规划者按分时段的行车干扰费率分配足够的有效作业时间，并预留准备时间。在每个启用的封锁时段内，机械作业规划者选择彼此分隔的连续区间，尽可能覆盖病害严重的待处理单元，同时为作业、启停和转场留足时间。如果剩余病害的处理价值足以抵偿追加时间的代价，就重新申请封锁时间。最终只对实际覆盖的单元实施养护，再把已处理和未处理单元的新测量值汇总为下一步的构件状态。

每个合成实例覆盖两天，依次执行战略规划、线路封锁时段分配、机械作业和测量反馈。在每次调用的实际输入下评价该层决策。论文中的埃因霍温至韦尔特案例采用单独的数据。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `days`, `completed_days`, `lower_call_count`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

通过独立枚举核验上层养护策略，以及两天的作业封锁窗口、区段分组和反馈安排。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


同一条连续线路分别有 1,000,000、1,000,001、1,000,002 个构件。每个构件沿两种持续劣化模式预测六步。初始养护选择共享三个班组名额，并受全线路机会约束限制。求解器依次核验战略选择、区段作业及滚动状态。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,000、1,000,001、1,000,002 个。

<!-- benchmark:paper-citation:start -->
## 论文来源

Zhou Su, Ali Jamshidi, Alfredo Núñez, Simone Baldi, Bart De Schutter (2017). Multi-level condition-based maintenance planning for railway infrastructures – A scenario-based chance-constrained approach. *Transportation Research Part C: Emerging Technologies*. [DOI](https://doi.org/10.1016/j.trc.2017.08.018) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

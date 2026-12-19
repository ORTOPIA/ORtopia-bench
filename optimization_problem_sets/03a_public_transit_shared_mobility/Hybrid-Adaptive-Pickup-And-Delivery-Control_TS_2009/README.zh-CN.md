# 动态接送任务的两步预测分派

[English](README.md) · **简体中文**

**P0483** · 公交与共享出行运营

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

调度员先为当前已知来电选车，把上车和下车依次插入既有站序；下一通来电按历史起讫类型分支，各分支可分别调整路线。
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

一位乘客来电时，调度员知道这位乘客在哪里上车、在哪里下车，也知道各辆车的位置、车上有哪些人，以及已经承诺的接送顺序。调度员要把这次接送插入一辆车的路线。一次绕行既可能延长车上乘客的行程，也可能让尚未上车的人多等几分钟。为衡量这种影响，调度员让车队沿每个候选方案行驶到下一次预测来电的时刻，再分别考虑各类可能的起讫点。每一类都有自己的后续接送方案，历史来电频数决定它在比较中的权重。现在只下达本次来电的调度指令。Cortés 等人在受圣地亚哥出行调查启发的三小时模拟中，对九辆四座车使用了这一方法。九区和四区方案分别校准出 4.8 分钟和 2.4 分钟的预测间隔。这些数值属于论文实验。见原文 PDF 第 4 页（刊页 30）式（3），第 7–8 页（刊页 33–34）式（11）–（16），第 11–13 页（刊页 37–39）第 4 节及图 3–5。

在 small_01 中，两辆空车分别从 0 和 0.5 公里处出发，各有一位已承诺接送的乘客。第 0 分钟，乘客 3 要从 1.5 公里处前往 2.5 公里处。调度员对每种插入方案推算第 2.5 分钟预测来电时两车的状态，再为 25 种可能的请求分别选择接送方案。各请求的概率来自历史频数。两车速度均为每分钟 0.5 公里，上下车不耗时。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `tier`, `status`, `objective`, `objective_value`, `clock_contract`, `alpha`, `probabilities`, `historical_counts`, `baseline_costs`, `subtracted_baseline_sum`, `initial_pre_insertion_states`, `apply_current_action`, `apply_current_routes`, `contingent_future_policy`, `certificate`, `dimensions`, `capacity`, `score_columns`, `trace_reader`, `enumeration_trace`, `formula_sources`, `scale_provenance`, `construction_crosswalk`, `scope`, `input_sha256`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

针对式（11）、（15）、（16）的两阶段路线起点模型，校验器穷举每个合法的共同插入及其预测分支，从实例重建路线、逐站载客量和时钟，再以独立的前缀动态规划核验分支下界与扣除基线后的期望车队费用。并列最优调度可提交各自的路线。

运行依赖包括 Python standard library

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


两辆接送车先处理一个当前订单，随后根据实际出现的未来起终区组合选择车辆。三个实例分别有 1,000,000、1,002,001、1,004,004 种有正概率的未来订单。检查器对每种起终区组合重算插入路线、时刻、载重及车队总成本。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,001、1,002,002、1,004,005 个。

<!-- benchmark:paper-citation:start -->
## 论文来源

Cristián E. Cortés, Doris Sáez, Alfredo Núñez, Diego Muñoz-Carpintero (2009). Hybrid Adaptive Predictive Control for a Dynamic Pickup and Delivery Problem. *Transportation Science*. [DOI](https://doi.org/10.1287/trsc.1080.0251) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

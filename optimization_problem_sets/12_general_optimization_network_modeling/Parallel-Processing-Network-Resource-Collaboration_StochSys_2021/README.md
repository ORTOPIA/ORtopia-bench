# On the Optimal Control of Parallel Processing Networks with Resource Collaboration and Multitasking

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0504** · 通用优化与网络建模

具有资源协作和多任务能力的加工网络调度

## 业务场景

在并行处理网络中，每个到达的作业进入所属类型的缓冲区，接受一次服务后离开。一个作业可能需要多项资源同时配合，同一项资源也可能服务于多种作业。例如，在医院中，一项检查可能需要医生和扫描设备同时到位，而另一项工作只需要这位医生。此时，先服务哪个缓冲区，会影响另一个缓冲区何时能够获得服务。调度者通过分配处理时间，使系统内所有作业的期望折现持有成本最小，其中也计入正在接受服务的作业。

<!-- scenario-figure:start -->
![具有资源协作和多任务能力的加工网络调度](assets/scene_zh.png)

具有资源协作和多任务能力的加工网络调度
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

![数学模型 1/3](assets/mathematical_model/page-01.svg)

![数学模型 2/3](assets/mathematical_model/page-02.svg)

![数学模型 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

原队列调度策略成本区间。

[查看十个实例的规模、策略及评价依据](data_instances/README.md)

## 复现与校验

[实例生成器](generator.py) · [求解代码](solver_code/solver.py) · [校验代码](solver_code/check_feasibility.py) · [提交模板](solution_template.json)

以下命令从本题目录运行。核验器重算登记策略及其评价。

```shell
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I001/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution reproduced/solution.json
```

## Lean 数学验证

在一个时点选定一个资源，按整数时间单位汇总所有使用该资源的作业，以余量表示空闲时间。
[原式](mathematical_model.tex#L16) · [公式与正反例](lean/Standard.lean)

消去排队网络中显式的资源空闲时间与各类在系统人数；保留每条服务时钟、队首服务、重负荷资源的非闲置条件及同一个扩散缩放折现持有成本。

对给定的更新计数、资源汇总及路径条件成立。折现期望作为同一泛函输入；不由此推出调度最优性或重交通极限。

[L6–31](mathematical_model.tex#L6-L31), [L33–43](mathematical_model.tex#L33-L43), [L56–67](mathematical_model.tex#L56-L67) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0504
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Erhun Özkan (2021). On the Optimal Control of Parallel Processing Networks with Resource Collaboration and Multitasking. *Stochastic Systems*. [DOI](https://doi.org/10.1287/stsy.2021.0075) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## 实证校准实例

[真实数据来源、模型输入、解与独立验证](empirical_data/empirical_01/README.md)

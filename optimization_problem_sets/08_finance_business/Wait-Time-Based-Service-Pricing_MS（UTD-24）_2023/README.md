# Wait Time–Based Pricing for Queues with Customer-Chosen Service Times

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0509** · 金融与商业

顾客自主选择服务时长时的等待时间定价

## 业务场景

以一座只有一台充电桩、始终可提供服务的公共快充站为例。司机到达时，先了解还要等多久才能开始充电，以及每单位充电时间的价格，再决定是否加入队列。加入的司机自行选择充电时长，运营方在其加入时便得知这一时长，司机会留下并完成所选时长的充电。因此，一次报价既影响当前司机的付款，也影响后续司机到达时需要等待的时间。

<!-- scenario-figure:start -->
![顾客自主选择服务时长时的等待时间定价](assets/scene_zh.png)

顾客自主选择服务时长时的等待时间定价
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

![数学模型 1/2](assets/mathematical_model/page-01.svg)

![数学模型 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

长期定价收益。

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

式 (6) 的参加阈值，选定服务时长的效用、总服务费和等待成本取整数，允许无差异时进入。
[原式](mathematical_model.tex#L49-L53) · [公式与正反例](lean/Standard.lean)

将到客的实际服务时长引为变量，用互斥的参加与拒绝条件代替指示函数。无差异时参加。双向恢复相同的服务时长、工作量动态和平均收入。

最优期望服务时长函数、适应性、工作量随机积分与长期平均收入算子在两侧共用，未重新推导顾客效用极值或平稳分布。

[L5–22](mathematical_model.tex#L5-L22), [L32–53](mathematical_model.tex#L32-L53) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0509
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Chen-An Lin, Kevin Shang, Peng Sun (2023). Wait Time–Based Pricing for Queues with Customer-Chosen Service Times. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2022.4474) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## 实证校准实例

[真实数据来源、模型输入、解与独立验证](empirical_data/empirical_01/README.md)

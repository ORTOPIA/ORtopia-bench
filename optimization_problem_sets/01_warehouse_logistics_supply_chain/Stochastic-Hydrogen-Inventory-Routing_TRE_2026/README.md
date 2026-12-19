# Constrained reinforcement learning for the dynamic inventory routing problem under stochastic supply and demand

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0501** · 仓储、物流、供应链

随机供需下的氢气库存、外售和配送决策

## 业务场景

一家绿氢供应商用车辆向分布在不同地点的客户供货。风能和太阳能发电的波动使每日氢气供应量具有不确定性，各客户的需求量也具有不确定性。供应商需要决定手中有多少库存留待以后使用、多少对外出售、多少直接送给各客户。向一家客户补货可以减少其缺货损失，但也会减少可供其他客户或以后各日使用的库存。

<!-- scenario-figure:start -->
![随机供需下的氢气库存、外售和配送决策](assets/scene_zh.png)

随机供需下的氢气库存、外售和配送决策
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

[查看 LaTeX 源文件](mathematical_model.tex)

![数学模型 1/2](assets/mathematical_model/page-01.svg)

![数学模型 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整场景说明](problem_description/model_details_CN.md)

长期轮访配送成本。

每例的 `instance.json` 以 `columns` 指定同目录的 NPZ 输入文件，包含站点参数。下载或复制实例时请一并保留，并用 `column_sha256` 校验。

[查看十个实例的规模、策略及评价依据](data_instances/README.md)

## 复现与校验

[实例生成器](generator.py) · [求解代码](solver_code/solver.py) · [校验代码](solver_code/check_feasibility.py) · [提交模板](solution_template.json)

以下命令从本题目录运行。核验器重算登记策略及其评价。

```shell
python -m pip install -r solver_code/requirements.txt
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I001/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution reproduced/solution.json
```

## Lean 数学验证

单站库存、配送量和容量使用同一整数单位，检查每日补给后的容量限制。
[原式](mathematical_model.tex#L19) · [公式与正反例](lean/Standard.lean)

消去仓端与各站的决策后库存，逐动作同时保留配送约束、溢出外售、缺货损失、下一状态和带任意续值的 Bellman 评分。

已给合法状态、车队容量和同一供需分布，证明决策步的代换。长期均值极限的存在以及求解策略的最优性不在该定理中。

[L17–32](mathematical_model.tex#L17-L32), [L36–60](mathematical_model.tex#L36-L60) · [重构及双向证明](lean/ReformulationCheck.lean) · [等价判据](lean/Judgement.lean)

从仓库根目录运行以下命令。
~~~sh
python lean/check.py --problem P0501
~~~

<!-- benchmark:paper-citation:start -->
## 论文来源

Umur Hasturk, Kees Jan Roodbergen, Evrim Ursavas, Albert H. Schrotenboer (2026). Constrained reinforcement learning for the dynamic inventory routing problem under stochastic supply and demand. *Transportation Research Part E: Logistics and Transportation Review*. [DOI](https://doi.org/10.1016/j.tre.2026.105207) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## 实证校准实例

[真实数据来源、模型输入、解与独立验证](empirical_data/empirical_01/README.md)

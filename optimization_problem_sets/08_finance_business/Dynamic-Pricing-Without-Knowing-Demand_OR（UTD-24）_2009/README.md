# Dynamic Pricing Without Knowing the Demand Function

[简体中文](README.md) · [English](README.en.md)

<a id="chinese"></a>

**P0522** · 金融与商业 · 非参数需求下的动态定价

## 业务场景

卖方面对有限库存和一个销售截止日。提价可以增加每件收入，也可能让顾客更少下单。卖方起初只知道需求函数的大致范围，每次调价都要根据之前的销售记录，在获取新信息、保留库存和赚取当前收入之间作出取舍。评价策略时，比较对象是一个预先知道真实需求函数的卖方。论文关心在所有允许的需求函数中，相对这个基准最多会损失多大比例的收入。

<!-- benchmark:compiled-math:start -->
## 数学模型

连续时间主模型允许卖方按历史调整报价。成交过程的泊松强度由报价和同一条未知需求曲线决定。式（5）定义知道需求曲线时的确定性收入基准，式（8）在所有允许的自适应策略中最小化最坏相对遗憾。对每个原始市场，交付中保存了可行策略、策略保证和式（8）的上下界。[LaTeX 模型](mathematical_model.tex)

已逐项对照作者稿第 11 页的假设 1。直接需求的斜率上界为上横线 K，逆需求的斜率上界为下横线 K 的倒数。

![数学模型 1/2](assets/mathematical_model/page-01.svg)

![数学模型 2/2](assets/mathematical_model/page-02.svg)
<!-- benchmark:compiled-math:end -->

## 题面与参考解

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [完整模型与场景说明](problem_description/model_details_CN.md)

为了实际求出定价策略，十个有限实例把信息更新时间离散化，各保留两条可能的需求曲线和三个报价动作。对手在期初选定一条曲线，卖方可以利用销量调整后续报价。小例 3 个通过有理数精确验证，中例 4 个和大例 3 个在 Gurobi 最优容差内求解。三个大例的完整历史模型均有超过 100 万条结构约束，经保留最优解的剪枝后完成求解。原式十例均存在上下界间隙。[实例定义、逐例结果与原式界限](data_instances/README.md)

## 复现与校验

[实例生成器](generator.py) · [有限模型求解器](solver_code/solver.py) · [原模型界限计算](solver_code/solve_original.py) · [独立策略校验器](solver_code/check_feasibility.py) · [提交模板](solution_template.json)

从本题目录运行以下命令。求解有限模型需要允许相应规模的 Gurobi 许可证。默认生成器可逐字节重现登记输入。校验器逐期检查提交策略的库存与报价，在两个固定市场下用有理数计算期望收入和遗憾，并复核原模型证书。

```shell
python -m pip install -r solver_code/requirements.txt
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file regenerated/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file regenerated/instance.json --solution reproduced/solution.json
python solver_code/solve_original.py --instance-file data_instances/small/I001/original_instance.json --output reproduced/original_reference.json
```

## 论文来源

Omar Besbes、Assaf Zeevi（2009）。Dynamic Pricing Without Knowing the Demand Function: Risk Bounds and Near-Optimal Algorithms. *Operations Research* 57(6), 1407–1420. [DOI](https://doi.org/10.1287/opre.1080.0640)

[论文作者稿](paper.pdf)

<!-- scenario-figure:start -->
## 场景图

![商家在销售期限内观察成交和剩余库存，调整下一次报价，目标是降低最坏情形下的相对收入遗憾。](assets/scene_zh.png)

商家在销售期限内观察成交和剩余库存，调整下一次报价，目标是降低最坏情形下的相对收入遗憾。
<!-- scenario-figure:end -->


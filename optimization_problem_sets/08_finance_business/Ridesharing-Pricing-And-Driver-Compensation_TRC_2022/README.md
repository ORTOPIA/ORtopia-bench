<a name="english"></a>

# Twelve-hour regional ride-sharing prices and driver pay

[English](#english) · [简体中文](#chinese)

**P0115** · Finance and Business

**Source paper:** Reinforcement learning for ridesharing: An extended survey

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0115 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A ridesharing provider chooses passenger prices and driver payments hour by hour over a twelve-hour operating period, responding to regional demand and vehicle availability. Each permitted combination has a supplied immediate net revenue and probabilities for the next operating state. Later decisions may adapt to the newly observed conditions. Using the predefined price and payment menu, the provider balances present earnings against future supply–demand changes to maximize expected discounted net revenue across the given operating scenario.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Qin, Zhiwei (Tony); Zhu, Hongtu; Ye, Jieping. (2022). Reinforcement learning for ridesharing: An extended survey. Transportation Research Part C: Emerging Technologies, 144, Article 103852. [DOI: 10.1016/j.trc.2022.103852](https://doi.org/10.1016/j.trc.2022.103852)

```bibtex
@article{P0115,
  author = {Qin, Zhiwei (Tony) and Zhu, Hongtu and Ye, Jieping},
  title = {{Reinforcement learning for ridesharing: An extended survey}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {144},
  pages = {103852},
  doi = {10.1016/j.trc.2022.103852},
  url = {https://doi.org/10.1016/j.trc.2022.103852}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2022.103852) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2022.103852)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.md) | Three small, four medium and three large instances with corresponding results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

## Large instances with a shared driver-trip reserve

The original twelve-hour model has nine supply/demand regimes per hour and 216 joint fare and wage quotes for three service areas. It has 23,328 pricing policy probabilities and 109 state values. The large cases are marked `coupled_extension`. Premium-pay bookings across the three areas use one reserve. Each decision debits the ceiling of the total expected premium trips across the areas, with the unused balance carried to the next hour. The original market transitions, driver supply, passenger demand and quoted rewards are preserved. The platform observes the opening balance and chooses a distribution of quotes at each subsequent state.

| Instance | Maximum opening reserve | Adjustable policy probabilities π | Independent probability directions | Bellman columns × rows | Occupation LP columns × rows |
| --- | ---: | ---: | ---: | ---: | ---: |
| I001 | 348 | 7,330,118 | 7,292,426 | 1,112,829 × 2,163,019 | 1,838,746 × 37,692 |
| I002 | 354 | 7,443,262 | 7,404,922 | 1,129,110 × 2,194,662 | 1,867,260 × 38,340 |
| I003 | 360 | 7,683,059 | 7,644,071 | 1,150,340 × 2,236,955 | 1,927,665 × 38,988 |

The original policy-evaluation formulation contains the probability of every affordable quote, one value per operating state and a terminal value. Its rows are the two policy normalization and evaluation equations per operating state plus one terminal equation. Its separate dimensions are 7,367,811 columns and 75,385 equalities, 7,481,603 columns and 76,681 equalities, 7,722,048 columns and 77,977 equalities.

The direct choices are the probabilities π of affordable quotes at reachable market states, with a unit-sum constraint per state. Forward support propagation starts from the opening distribution. Occupation-flow replay and backward policy evaluation both recover the market return. The Bellman variables are state values and expected continuation returns. Each physically distinguishable successor market and trip-balance distribution receives one expectation equation; terminal rewards enter the quote comparison directly. The table gives each independently solved Gurobi LP’s presolve input counts. Dynamic programming supplies an initial set of actual occupation columns and Bellman quote rows. Full action pricing and full separation check all affordable quotes after optimization.

Run `python generator.py --scale large --size 9 --reserve-trips 348 --seed 20261122 --time-limit 3600 --out generated/I001` in this directory. I002 and I003 use 354 and 360 trips, with seeds 20261123 and 20261124. The older six-trip accounting is reproducible using `--reserve-blocks`.

## Submitting a randomized pricing policy

For a large instance, each state in `decisions.policy_action_index` accepts an action index, a probability vector in the input action order, or a sparse probability map. For example, `{"0": 0.25, "8": 0.75}` assigns 25% to action 0 and 75% to action 8. Supply every operating state and reserve balance. Probabilities must sum to one and every action with positive probability must be affordable at that balance. The checker recomputes the state values and expected initial return.

---

<a name="chinese"></a>

# 十二小时区域网约车定价与司机报酬

[English](#english) · [简体中文](#chinese)

**P0115** · 金融与商业

**论文原名：** Reinforcement learning for ridesharing: An extended survey

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 1 页](assets/mathematical_model_zh/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

网约车服务商需要在一个十二小时运营期内，根据各区域需求和车辆可用情况，逐小时选择乘客价格与司机报酬。每种选择对应给定的当前净收益和下一小时状态变化概率，平台可以按观察到的状态调整后续策略。可用价格与报酬组合来自预设清单。目标是在这一给定运营情景中，权衡眼前收入与后续供需变化，提高整个运营期的预期折扣净收益。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Qin, Zhiwei (Tony); Zhu, Hongtu; Ye, Jieping. (2022). Reinforcement learning for ridesharing: An extended survey. Transportation Research Part C: Emerging Technologies, 144, Article 103852. [DOI: 10.1016/j.trc.2022.103852](https://doi.org/10.1016/j.trc.2022.103852)

```bibtex
@article{P0115,
  author = {Qin, Zhiwei (Tony) and Zhu, Hongtu and Ye, Jieping},
  title = {{Reinforcement learning for ridesharing: An extended survey}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {144},
  pages = {103852},
  doi = {10.1016/j.trc.2022.103852},
  url = {https://doi.org/10.1016/j.trc.2022.103852}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2022.103852) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2022.103852)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与可行性校验 |
| [data_instances](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

`generator.py` 包含实例构造、求解、可行性校验代码及所需基础数据，可单独运行。运行 `python generator.py --help` 查看规模、随机种子及输出参数。请安装该题使用的第三方库，使用 Gurobi 的题目需配置许可证。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->

## 大实例的业务耦合

原题有 12 个小时、每小时 9 种供需状态、216 种三片区报价及工资组合。原策略包含 23,328 个概率和 109 个状态价值。大实例标为 `coupled_extension`。三个片区共用高薪司机行程额度。按所选报价算出三个片区当期的高薪载客量，合计后向上取整，扣除相应行程数，剩余额度逐小时结转。司机供给、乘客需求、市场转移及收益仍由原模型给出。平台观察开市时的随机额度，并在看到每个状态后选择定价策略。

| 实例 | 开市额度上限 | 可变策略概率 π | 独立概率方向 | Bellman 列 × 行 | 占用 LP 列 × 行 |
| --- | ---: | ---: | ---: | ---: | ---: |
| I001 | 348 | 7,330,118 | 7,292,426 | 1,112,829 × 2,163,019 | 1,838,746 × 37,692 |
| I002 | 354 | 7,443,262 | 7,404,922 | 1,129,110 × 2,194,662 | 1,867,260 × 38,340 |
| I003 | 360 | 7,683,059 | 7,644,071 | 1,150,340 × 2,236,955 | 1,927,665 × 38,988 |

原始策略评价式含每个可付报价的概率、每个时段状态的价值和一个终态价值。按每状态一条概率归一式、一条策略价值等式和一条终态等式计数，其三例依次为 7,367,811 列与 75,385 条等式、7,481,603 列与 76,681 条等式、7,722,048 列与 77,977 条等式。

直接业务决策是可到达状态下各可付报价的概率 π。每个状态的概率和为一。前向传播从开市分布出发，确定可到达状态。完整概率占用方程与逆向 Bellman 递推分别回放收益。Bellman 模型的变量为状态价值及后续收益期望。每种后续分布根据原市场转移和可区别的剩余行程确定，只保留一个期望等式，末期的常数收益直接进入报价比较。两个 Gurobi 模型先后独立求解，表中分别列出各自预求解前的行列数。动态规划为占用 LP 选取初始列、为 Bellman 模型选取实际报价行。求解后逐个检查全部可付报价的对偶检验数和 Bellman 不等式。

在本题目录运行 `python generator.py --scale large --size 9 --reserve-trips 348 --seed 20261122 --time-limit 3600 --out generated/I001`。后两例的额度为 354、360，种子为 20261123、20261124。`--reserve-blocks` 可复现旧版每六个高薪行程折为一块的输入。

## 提交随机定价策略

大实例的 `decisions.policy_action_index` 允许逐状态填写一个动作编号、与实例动作表同序的概率数组，或仅列出正概率动作的对象。例如，`{"0": 0.25, "8": 0.75}` 表示在该状态按 25% 和 75% 的概率分别选两个动作。每个状态和剩余额度都要填写，正概率动作必须付得起，概率之和须为 1。验解器按提交的概率重算每个状态的价值和初始期望收益。

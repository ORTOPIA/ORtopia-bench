<a name="english"></a>

# Order Allocation and Busy-Time Pay for Crowdsourced Last-Mile Delivery

[English](#english) · [简体中文](#chinese)

**P0004** · Warehousing, Logistics and Supply Chains

Finance and Business. The platform also sets couriers’ hourly compensation for busy time.

**Source paper:** Crowdsourcing Last-Mile Deliveries

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0004 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0004 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery platform decides what share of orders to assign to crowdsourced drivers and how much to pay for their travel and service time. Driver numbers, batch sizes, and assignments are already fixed. Uncertain arrivals, service durations, and drivers' opportunity costs require capacity reserves, attractive compensation, and delivery guarantees that account for waiting accumulated across successive batches. The platform balances driver payments against third-party delivery charges to minimize a conservative upper estimate of cost per order.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Fatehi, Soraya; Wagner, Michael R. (2022). Crowdsourcing Last-Mile Deliveries. Manufacturing & Service Operations Management, 24(2), 791–809. [DOI: 10.1287/msom.2021.0973](https://doi.org/10.1287/msom.2021.0973)

```bibtex
@article{P0004,
  author = {Fatehi, Soraya and Wagner, Michael R.},
  title = {{Crowdsourcing Last-Mile Deliveries}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2022},
  volume = {24},
  number = {2},
  pages = {791--809},
  doi = {10.1287/msom.2021.0973},
  url = {https://doi.org/10.1287/msom.2021.0973}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2021.0973) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2021.0973)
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

## Million-variable large instances

The two market-wide policy decisions in equation (14) are the crowdsourced share P and wage w. Each batch service expression G and each batch-history expression F has its own Gurobi column, linked by an equality to the same x=1/P and bounded above by the original deadline. The first case has 2,000 G columns, 999,000 F columns and two policy columns, for 1,001,002 columns before presolve. The submission stores P, w, all G values by batch, then F values by increasing lag and batch. Encode little-endian float64 values with zlib and Base64. The public checker also accepts a JSON object with just P and w and an optional objective_value. It reconstructs each service quantity from the instance, checks its deadline and evaluates the objective.

```bash
python generator.py --scale large --batch-service --size 1000 --seed 20260041 --time-limit 3600 --out generated/I001
```

---

<a name="chinese"></a>

# 众包末端配送的订单分配与忙时工资安排

[English](#english) · [简体中文](#chinese)

**P0004** · 仓储、物流、供应链

金融与商业。平台同时设定配送员按工作时间计酬的报酬。

**论文原名：** Crowdsourcing Last-Mile Deliveries

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0004 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送平台在既定司机人数、订单批量和分工下，决定交给众包司机的订单比例，以及只针对行驶和现场服务支付的工资。订单到达、服务时长和司机机会成本存在波动，安排必须留出运力余量，使工资足以吸引司机，并让每批订单及连续批次积累的等待满足承诺时限。平台在众包支出与第三方承运费用之间权衡，降低保守估计的每单总费用上界。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Fatehi, Soraya; Wagner, Michael R. (2022). Crowdsourcing Last-Mile Deliveries. Manufacturing & Service Operations Management, 24(2), 791–809. [DOI: 10.1287/msom.2021.0973](https://doi.org/10.1287/msom.2021.0973)

```bibtex
@article{P0004,
  author = {Fatehi, Soraya and Wagner, Michael R.},
  title = {{Crowdsourcing Last-Mile Deliveries}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2022},
  volume = {24},
  number = {2},
  pages = {791--809},
  doi = {10.1287/msom.2021.0973},
  url = {https://doi.org/10.1287/msom.2021.0973}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2021.0973) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2021.0973)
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

## 百万变量大实例

大实例保留原式 (14) 的两个全市场决策，即众包比例 P 和工资 w。每个批次的 G 和每个批次与历史轮次组合的 F 都是原式定义的服务时限表达式。这里将每一项建成单独的 Gurobi 变量，并通过等式与同一个 x=1/P 相连。Alpha 是各项共同的上界。首例的 2,000 个 G、999,000 个 F 和 2 个政策变量一共形成 1,001,002 个预求解前的变量。提交向量依次存放 P、w、各批次的 G，再按历史轮数和批次递增顺序存放 F，采用小端 float64、zlib 压缩和 Base64 编码。 单独求解原式的参赛者也可向公开验解器提交仅含 P、w 的 JSON 对象，可选填 objective_value。验解器从实例重算所有服务量、逐项核对时限并计算目标值。

```bash
python generator.py --scale large --batch-service --size 1000 --seed 20260041 --time-limit 3600 --out generated/I001
```

## 实地观测校准的规划实例

[西雅图单件投递的众包比例与忙时工资](empirical_data/P0004_I011/README.md)用 4 条真实单件投递的现场作业时间校准鲁棒模型。在给定 4 名司机、每批 8 个订单的九小时服务情景下，最优众包比例为 71.1082%，忙时工资为 23.6842 美元/小时，鲁棒成本上界为 10.852214 美元/单。

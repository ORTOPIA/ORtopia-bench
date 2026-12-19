# 电动需求响应公交的多趟接送与机会充电

[English](README.md) · **简体中文**

**P0152** · 公交与共享出行运营

能源与基础设施。联合选择车辆或飞行服务计划与补能计划，决定充电时机、时长或电量。

**论文原名：** Electric demand-responsive transit routing with opportunity charging strategy

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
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
## 场景概述

电动需求响应公交运营方需要安排车辆多趟接客，并把同趟乘客送往指定的目的车场。方案同时决定启用车辆、各趟路线、接车时间、趟间等待和机会充电。每个请求必须完成，车辆座位、电池电量、充电可用性以及相邻趟次的时间衔接都有限制，能耗还随载客重量变化。目标是平衡用车与趟次费用、接车时间偏差、行驶和充电成本。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Li, Xin; Huang, Jingou; Guan, Yu; Li, Yanhao; Yuan, Yun. (2022). Electric demand-responsive transit routing with opportunity charging strategy. Transportation Research Part D: Transport and Environment, 110, Article 103427. [DOI: 10.1016/j.trd.2022.103427](https://doi.org/10.1016/j.trd.2022.103427)

```bibtex
@article{P0152,
  author = {Li, Xin and Huang, Jingou and Guan, Yu and Li, Yanhao and Yuan, Yun},
  title = {{Electric demand-responsive transit routing with opportunity charging strategy}},
  journal = {Transportation Research Part D: Transport and Environment},
  year = {2022},
  volume = {110},
  pages = {103427},
  doi = {10.1016/j.trd.2022.103427},
  url = {https://doi.org/10.1016/j.trd.2022.103427}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trd.2022.103427) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trd.2022.103427)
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

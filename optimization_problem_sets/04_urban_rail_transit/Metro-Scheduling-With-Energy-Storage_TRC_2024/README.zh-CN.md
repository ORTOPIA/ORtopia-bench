# 地铁时刻调整、候车与再生能量利用

[English](README.md) · **简体中文**

**P0360** · 城市轨道交通

能源与基础设施。决定再生制动能量的分配和储能利用。

**论文原名：** Real-time train regulation in the metro system with energy storage devices: An efficient decomposition algorithm with bound contraction

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

地铁运营方面对运行和停站扰动，微调列车运行时长与停站时间，并协调对向列车间的再生制动能量传递及站点储能利用。时间调整会影响车头间隔、乘客等待、上车人数和列车能耗；列车容量不足时，滞留乘客由后车承接。方案须保持安全间隔、必要停站与折返时间，并满足能量传递重叠、储能容量和效率要求。目标是兼顾时刻稳定、乘客等待、外部用电和调整幅度。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Li, Shukai; Yuan, Yin; Chen, Zebin; Yang, Lixing; Yu, Chengpu. (2024). Real-time train regulation in the metro system with energy storage devices: An efficient decomposition algorithm with bound contraction. Transportation Research Part C: Emerging Technologies, 159, Article 104493. [DOI: 10.1016/j.trc.2024.104493](https://doi.org/10.1016/j.trc.2024.104493)

```bibtex
@article{P0360,
  author = {Li, Shukai and Yuan, Yin and Chen, Zebin and Yang, Lixing and Yu, Chengpu},
  title = {{Real-time train regulation in the metro system with energy storage devices: An efficient decomposition algorithm with bound contraction}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {159},
  pages = {104493},
  doi = {10.1016/j.trc.2024.104493},
  url = {https://doi.org/10.1016/j.trc.2024.104493}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2024.104493) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2024.104493)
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


大实例将同一条十站运营线路的在途列车扩展为输入指定的数量。相邻列车共享发车间隔、候车队列和站内储能；每一对制动与牵引列车均有再生电能传输量及实际时间重叠容量约束。求解仍采用有界坐标搜索，返回可行调度。

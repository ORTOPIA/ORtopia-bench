# 泊松到达率未知时有限库存的贝叶斯动态定价

[English](README.md) · **简体中文**

**P0491** · 金融与商业

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

卖家根据剩余库存、成交时刻及等待时间更新对到店率的判断，并调整售价。未购买的到访和顾客支付意愿不可见。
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

客流未知时如何为一批冬装定价

一家商店已经收到了某款冬装的全部库存。每件商品相同，只能整件出售，售完不再补货。店长要决定现在标多少钱，以及以后如何随销售情况调价。模型没有固定的清仓日期。收入按给定的正折现率连续折现，越晚收到的同一笔货款，现值越低。

商店知道顾客最高愿付价格的分布。该分布在正半轴上有可微密度，风险率单调不减。商店不清楚的是潜在顾客到来的快慢。这款商品有一个贯穿整个销售期的真实到达率。店长起初用有限个伽马分布及各自的概率描述对它的认识。给定这个隐藏的到达率，顾客按泊松过程到达。每位顾客独立地具有一个最高愿付价格。有货且标价不高于该价格时，顾客买走一件，否则永久离开。店长看得到成交时间，看不到到店后未购买的顾客。

因此，同样一个没有成交的下午，在不同标价下意味着不同的事。若标价低到几乎人人都愿意购买，长时间没有成交会使店长更倾向于认为客流低。若标价很高，则可能已有多位顾客到店又离开。店长记录余货，并结合成交及等待期间的标价更新对客流的判断。每成交一次，库存减少一件，各伽马分量的形状参数均增加一。等待期间，把顾客接受标价的概率对时间积分，所得增量加到每个分量的率参数上。成交还会按各分量在成交前的平均到达率重新加权。

店长要选一条可测的定价规则，以当前库存和到达率的后验分布参数为依据。有货时允许报任意有限实数价格，售罄时报正无穷。目标是使各笔货款折现后之和的期望最大，计入最后一件的货款，并对未知到达率、顾客到达和最高愿付价格一同取期望。把负标价改成零会保留相同的成交记录，收入只会增加或持平。

十个冻结算例均采用指数分布的最高愿付价格。同一算例中，所有权重为正的分量都描述同一个不确定的伽马到达率，因此分量权重保持不变，对客流的估计仍会更新。这些算例给出了最优期望收入的认证区间及所返回规则的收入损失上界。对于形状或率参数不同的正权重分量，论文对等待期间如何更新权重给出了相互冲突的公式，现有证书的适用范围止于上述算例。

<!-- benchmark:scenario-summary:end -->

三个大实例分别有 1,000,000、1,000,101、1,000,202 个库存状态的报价可调整。求解器先用论文的 Bellman 递推构造候选报价，再为同一家店每个库存状态的两个报价做折现占用线性规划。库存 I001 的报价子问题有 2,000,000 列和 1,000,000 行。完整贝叶斯模型仍采用原先验上的下界和允许后验反馈的全局上界。

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `actions`, `certificates`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

在允许的反馈策略全体上核验最优收益区间，并量化给定策略的最优间隙。

运行依赖包括 Python 3.10+ (standard library)

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Vivek F. Farias, Benjamin Van Roy (2010). Dynamic Pricing with a Prior on Market Response. *Operations Research*. [DOI](https://doi.org/10.1287/opre.1090.0729) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->


## 实证校准实例

[真实数据来源、模型输入、解与独立验证](empirical_data/empirical_01/README.md)

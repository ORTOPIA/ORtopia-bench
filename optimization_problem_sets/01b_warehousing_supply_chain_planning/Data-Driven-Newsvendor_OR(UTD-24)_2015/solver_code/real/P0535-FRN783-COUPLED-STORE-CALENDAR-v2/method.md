# P0535　单周期订货

实例 `P0535-FRN783-COUPLED-STORE-CALENDAR-v2`　|　逐项参考解

## 求解方法

隔离样本分位数与事后左右导数证书

1. 先只向隔离的 Python 子进程逐行传 b、h、单位刻度和当行样本，使用第 ceil(Nb/(b+h)) 个顺序统计量。定单脚本不读取候选、日历、种子或留出数据。冻结全部订单序列摘要后才打开评估材料。
2. 对每个实数订单，成本是凸函数。对权重和 M，若 (b+h)·W(D<q)≤bM≤(b+h)·W(D≤q)，其左右导数夹住0。用整数交叉相乘逐个核对，样本均值目标上下界均是 assessed[i][1]。
3. 在给定留出总体中，按同门店和相对日期权重计算每项条件分布。逐行核对 assessed[i][2] 为总体左侧临界分位数，assessed[i][3] 为事后总体最优成本下界，assessed[i][0] 为按订货时信息求得的可行订单的总体成本上界，assessed[i][4] 是两者精确差额。仅在上下界相同的行认定该订单实现总体最优。
4. 有限样本本身不能识别未知总体的临界分位数。同一非空样本在两个不同总体下均可有正概率出现，例如各保留小量实证分布权重，其余权重分别集中于0与大于样本最大值的正数。若实证权重小于 min(b,h)/(b+h)，两总体唯一最优订单不同。故不把利用评估总体的分位数当作订货决策。

参考值与输入各行一一对应，保留样本决策时的信息限制。

## 结果

各分量保存在结果文件的 benchmark.value 中。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0535 real "P0535-FRN783-COUPLED-STORE-CALENDAR-v2" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Data-Driven-Newsvendor_OR(UTD-24)_2015/solutions/real/P0535-FRN783-COUPLED-STORE-CALENDAR-v2/reference_solution.json"
```

输入文件 SHA-256 为 `40eb05a24d6a5c51f1931f5f27a473ee2620acd3ac655327161b74d7372abdd2`。

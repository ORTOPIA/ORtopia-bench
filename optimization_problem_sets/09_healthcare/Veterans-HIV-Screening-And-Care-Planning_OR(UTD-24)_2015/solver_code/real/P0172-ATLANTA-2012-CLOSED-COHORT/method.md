# P0172　筛查、检测与照护资源规划

实例 `P0172-ATLANTA-2012-CLOSED-COHORT`　|　上下界

## 求解方法

按照各期筛查、检测和照护分配递推人群状态，逐期核查资源消耗。用可行策略计算收益下界，另一端采用相同转移数据的全局上界。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

下界约为 1153397.965098，上界约为 1153439.410779，相对界宽为 0.0035933548%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0172 real "P0172-ATLANTA-2012-CLOSED-COHORT" --strict --solution "optimization_problem_sets/09_healthcare/Veterans-HIV-Screening-And-Care-Planning_OR(UTD-24)_2015/solutions/real/P0172-ATLANTA-2012-CLOSED-COHORT/bounds.json"
```

输入文件 SHA-256 为 `004944fa9459045394cd8caac776c9e83ada4448cabc1cfaab514ca5217ed587`。

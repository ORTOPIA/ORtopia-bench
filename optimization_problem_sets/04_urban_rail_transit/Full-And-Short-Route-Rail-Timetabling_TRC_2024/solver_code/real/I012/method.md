# P0158　全程与短线列车协同运营

实例 `I012`　|　参考解

## 求解方法

把全程车和短线车的发车表与车辆折返关系配对。按相邻发车区间递推各站候车量，在允许折返时间内匹配上一趟车辆，按已使用车队和服务情况评价。

## 结果

参考值为 0.08943931187835062。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0158 real "I012" --strict --solution "optimization_problem_sets/04_urban_rail_transit/Full-And-Short-Route-Rail-Timetabling_TRC_2024/solutions/real/I012/reference_solution.json"
```

输入文件 SHA-256 为 `8475a8b60194dd291db2804fce8731038a24b902cb76cc7d2fe08a66dd2bd7fa`。

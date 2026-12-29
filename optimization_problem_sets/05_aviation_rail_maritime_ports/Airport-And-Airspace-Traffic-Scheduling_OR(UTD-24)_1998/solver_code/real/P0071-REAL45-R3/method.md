# P0071　同时考虑机场与航路容量的航班时刻安排

实例 `P0071-REAL45-R3`　|　上下界

## 求解方法

使用航路拥堵价格正反向递推，筛选服务路径重组的候选，固定三个已闭合日期。定界沿用逐日全120分钟阈值定界，限制求解的局部界不用于全局定界。各日之间最大延误下无资源重叠和衔接冲突。原始全时域原核验后才接收排程。

按航班衔接链的前缀最优值分解非负费用，逐条跟踪航班与容量余量。将不同切法下已证的局部界按非负比例相加，逐项检查计入系数不超过一。整数复核比例后按天向上取整。

## 结果

下界约为 5478，上界约为 5533，相对界宽为 0.99403579%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0071 real "P0071-REAL45-R3" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Airport-And-Airspace-Traffic-Scheduling_OR(UTD-24)_1998/solutions/real/P0071-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `f9358d7158cb0746b5c565517bae991cc1613bf26d966f8f72dc7f3a329dfd39`。

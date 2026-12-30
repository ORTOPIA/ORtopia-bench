# P0179　航班扰动后的机型分配、巡航速度与飞机交换

实例 `P0179-BTS-NEXT-SERVICE`　|　上下界

## 求解方法

保留 445 对候选交换。用乘客容量不等式排除不相容机型，逐航段构造凸燃油函数的切线下界，再由航班接续关系传播延误。以可行速度重算上界。

## 结果

下界约为 -669123.6461519，上界约为 -669110.0675975。相对界宽约为 0.00202935%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0179 real "P0179-BTS-NEXT-SERVICE" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Aircraft-Recovery-With-Cruise-Speed-Control_OR(UTD-24)_2014/solutions/real/P0179-BTS-NEXT-SERVICE/bounds.json"
```

输入文件 SHA-256 为 `e98c6af83a9f37df4bd71a26a6793c2b3855f3fd223e962eb2df94a81439d395`。

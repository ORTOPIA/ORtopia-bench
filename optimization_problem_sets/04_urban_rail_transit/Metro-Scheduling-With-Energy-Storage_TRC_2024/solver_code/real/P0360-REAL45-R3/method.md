# P0360　地铁时刻调整、候车与再生能量利用

实例 `P0360-REAL45-R3`　|　上下界

## 求解方法

运行时刻与客流等待平方项的全域切线下界，配合能量守恒、最小载客量和最短辅助耗能下界。

## 结果

下界约为 16740680.76391，上界约为 16881911.91657。相对界宽约为 0.836583%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0360 real "P0360-REAL45-R3" --strict --solution "optimization_problem_sets/04_urban_rail_transit/Metro-Scheduling-With-Energy-Storage_TRC_2024/solutions/real/P0360-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `c213342b376bb80e3e1dd6355ef40a6e67657d027e51f5893c74d68c47720559`。

# P0437　兼顾毒性与手术目标的组合化疗离散给药安排

实例 `P0437-NAC-CBC-110`　|　上下界

## 求解方法

按给药序列递推治疗反应和毒性，逐期检查毒性及手术条件。保留完整方案的目标值与同版全局界。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

下界约为 68.319552413361，上界约为 68.383937001718，相对界宽为 0.094151626%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0437 real "P0437-NAC-CBC-110" --strict --solution "optimization_problem_sets/09_healthcare/Combination-Chemotherapy-Dose-Scheduling_IJOC(UTD-24)_2024/solutions/real/P0437-NAC-CBC-110/bounds.json"
```

输入文件 SHA-256 为 `5e8a771fe8432d89ee1ff0cb902f2b418cf8bceae1a53184a3b2fb0da85bd462`。

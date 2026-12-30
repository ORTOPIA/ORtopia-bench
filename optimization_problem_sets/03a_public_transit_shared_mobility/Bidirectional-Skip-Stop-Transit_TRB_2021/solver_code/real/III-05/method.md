# P0529　异质客流下的越站公交

实例 `III-05`　|　上下界

## 求解方法

在完整连续可行域上分段计算费用下界，并以满足双向服务、站距和发车间隔约束的设计给出费用上界。

## 结果

下界约为 127.35，上界约为 127.9552。相对界宽约为 0.472978%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0529 real "III-05" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Bidirectional-Skip-Stop-Transit_TRB_2021/solutions/real/III-05/bounds.json"
```

输入文件 SHA-256 为 `1dc04cf1414a59c98b440e593db07789ea4c83ef8e3f09133e9ee106f71927a9`。

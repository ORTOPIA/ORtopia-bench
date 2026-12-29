# P0529　异质客流下的越站公交

实例 `III-05`　|　参考解

## 求解方法

取双向均为全停的可行设计，分方向计算间隔并固定站距。将客流按出行方向汇总，核对容量并计入候车、车内及接驳时间。

## 结果

参考值为 133.66310598819712。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0529 real "III-05" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Bidirectional-Skip-Stop-Transit_TRB_2021/solutions/real/III-05/reference_solution.json"
```

输入文件 SHA-256 为 `c8cf65b77a38d7272b34fdea8c093e584a2dc2ed63ceda68bfa765e3402afbd5`。

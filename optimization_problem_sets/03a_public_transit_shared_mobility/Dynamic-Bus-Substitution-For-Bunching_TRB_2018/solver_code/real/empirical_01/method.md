# P0502　用备用公交车替换运营车辆以缓解串车

实例 `empirical_01`　|　参考解

## 求解方法

逐个调度时点找出可达的空闲备用车。仅对偏离超过阈值的车辆，按绝对偏差从大到小选择替换对象并更新后续可用性。

## 结果

参考值为 52260.71233145391。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0502 real "empirical_01" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Dynamic-Bus-Substitution-For-Bunching_TRB_2018/solutions/real/empirical_01/reference_solution.json"
```

输入文件 SHA-256 为 `79c9ac51f31c454617acdb22f4608545ceb736f1e61c6e7b9bf76a259d12c0ee`。

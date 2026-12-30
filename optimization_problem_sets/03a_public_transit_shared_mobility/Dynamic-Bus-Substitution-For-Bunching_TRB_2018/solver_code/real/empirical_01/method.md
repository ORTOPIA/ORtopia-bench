# P0502　用备用公交车替换运营车辆以缓解串车

实例 `empirical_01`　|　发散证明

## 求解方法

按原文保留无限期、无折扣总成本。检查车辆替换后的可达位置，推导每个系统步的正等候费下界。累计总成本发散，证书给出推导过程。

## 结果

无限期总成本为正无穷。

答案文件为 `certificate.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python "optimization_problem_sets/03a_public_transit_shared_mobility/Dynamic-Bus-Substitution-For-Bunching_TRB_2018/solver_code/real/empirical_01/model.py"
```

输入文件 SHA-256 为 `ee37a02f0eabdd37b304a9b985ffb6c90568d9151bff9cd5c70acf7f67160eea`。

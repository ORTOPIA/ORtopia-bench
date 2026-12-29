# P0047　考虑换乘与拥挤感受的拨召车辆服务

实例 `P0047-REAL45-R3`　|　上下界

## 求解方法

按每辆车的搭乘交集计算实际换乘人数、卸车和上车时长，共享乘客与换车乘客分别受各自两段衔接时间约束。对无共同乘客的车对放松车辆衔接。枚举全部分段顺序，再为具有共同乘客的两段匹配施加换车人数、卸载准备时间和感知时长的联合限制。由同一车辆衔接时，增加最小差分约束检验，仅对下界保留无共同乘客路线之间的自由匹配。

## 结果

下界约为 1177844327，上界约为 1189649138，相对界宽为 0.99229349%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0047 real "P0047-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Dial-A-Ride-With-Passenger-Transfers_TRC_2023/solutions/real/P0047-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `cefdbe8a0f9ffb34d6ea989d291918cea7b2166e2b0c6f7bf87095827243b47f`。

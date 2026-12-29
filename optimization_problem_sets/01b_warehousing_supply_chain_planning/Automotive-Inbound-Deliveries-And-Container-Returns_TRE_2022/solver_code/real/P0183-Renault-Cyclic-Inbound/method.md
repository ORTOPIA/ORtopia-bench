# P0183　汽车入厂配送与循环载具安排

实例 `P0183-Renault-Cyclic-Inbound`　|　上下界

## 求解方法

每个供应商枚举周期允许的一、二、四次发货及申报频率。零担双次在双向费率断点和区间端点枚举，四次各占四分之一。整车双次枚举车数变化断点，四次非均分以总车数向上取整下界。快递枚举各档次数，将需至少四分之一的日期置于大档可使总最低量最小。放松仓储和每日到货分配，用四日快递总次数背包得原题全局下界，方案保留所有逐日约束。

## 结果

下界约为 483252.71694693，上界约为 485705.1940032，相对界宽为 0.5049312%。端点以结果文件中的原始数值为准。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。

```sh
python "optimization_problem_sets/01b_warehousing_supply_chain_planning/Automotive-Inbound-Deliveries-And-Container-Returns_TRE_2022/solver_code/real/P0183-Renault-Cyclic-Inbound/optimize_real.py" "optimization_problem_sets/01b_warehousing_supply_chain_planning/Automotive-Inbound-Deliveries-And-Container-Returns_TRE_2022/data_instances/real/P0183-Renault-Cyclic-Inbound/instance.json" P0183-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0183 real "P0183-Renault-Cyclic-Inbound" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Automotive-Inbound-Deliveries-And-Container-Returns_TRE_2022/solutions/real/P0183-Renault-Cyclic-Inbound/bounds.json"
```

输入文件 SHA-256 为 `74b483dad6ab826505dd0c7533348ecaf55677ad98d913cf031cfbfd66a71ca5`。

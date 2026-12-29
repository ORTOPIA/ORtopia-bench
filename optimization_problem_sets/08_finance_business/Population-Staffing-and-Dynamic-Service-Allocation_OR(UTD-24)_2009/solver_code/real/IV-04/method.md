# P0524　呼叫中心人员配置与动态服务分配

实例 `IV-04`　|　上下界

## 求解方法

服务率高于放弃率，耦合下满负荷服务同时最小化人数和排队。人员增多时放弃损失单调不增，用区间左端人员成本加右端放弃损失作全区间下界。人员成本排除6及以上，大于155次到达与泊松截断用尾部一阶矩控制。

## 结果

下界约为 177.76416420182，上界约为 177.76416426159，相对界宽为 3.3621293e-08%。端点以结果文件中的原始数值为准。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 numpy, scipy。

```sh
python "optimization_problem_sets/08_finance_business/Population-Staffing-and-Dynamic-Service-Allocation_OR(UTD-24)_2009/solver_code/real/IV-04/optimize_real.py" "optimization_problem_sets/08_finance_business/Population-Staffing-and-Dynamic-Service-Allocation_OR(UTD-24)_2009/data_instances/real/IV-04/instance.json" P0524-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0524 real "IV-04" --strict --solution "optimization_problem_sets/08_finance_business/Population-Staffing-and-Dynamic-Service-Allocation_OR(UTD-24)_2009/solutions/real/IV-04/bounds.json"
```

输入文件 SHA-256 为 `c74b2cf4638267505251495b86040db866675301eb77ba2d141ff104eabd83a5`。

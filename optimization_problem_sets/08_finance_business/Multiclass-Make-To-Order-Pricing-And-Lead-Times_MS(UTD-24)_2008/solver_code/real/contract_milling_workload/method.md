# P0485　双端反射工作量的平稳需求控制

实例 `contract_milling_workload`　|　最优解

## 求解方法

平均成本HJB平方配方及反射边界，正切根逐步区间夹逼。

1. 输入中两类名义到达率都取1/(m₁+m₂)，总工作负荷1且与线性逆需求的无约束峰值一致，故κw=0。记α为二次成本系数，V为扩散方差，β为上端调节成本，W为区间宽度。
2. 令t为(0,π/2)内满足2αVt tan t=βW的唯一根，取ψ*=V(t/W)tan(tw/W)。单调性及β²≤(2αK′)²保证原漂移界。
3. 取相对值函数导数H′=2αψ*，故H′(0)=0、H′(W)=β。对任意ψ有αψ²−ψH′+VH″/2=αV²(t/W)²+α(ψ−ψ*)²。
4. 对反射过程应用Itô公式，上端项抵消原调节费，下端项为零。H及导数在紧区间有界，期望终端差除以时间趋零，平均成本下界在ψ*达到。

## 结果

目标值为 25.130531701795576。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0485 real "contract_milling_workload" --strict --solution "optimization_problem_sets/08_finance_business/Multiclass-Make-To-Order-Pricing-And-Lead-Times_MS(UTD-24)_2008/solutions/real/contract_milling_workload/optimal_solution.json"
```

输入文件 SHA-256 为 `41ccead7321855ed260d22bd8a12676fabf37b14ab5702c7cc846f3023852bdd`。

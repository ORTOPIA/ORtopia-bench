# P0074　利用历史配对信息选择稳健投资组合

实例 `I012`　|　上下界

## 求解方法

按登记顺序读取样本，逐块核对解压后的摘要和行数。用整数运算累计候选目标区间及对偶下界。解开原数据分卷后，将 ORTOPIA_EMPIRICAL_DIR 指向样本块目录。certify.py 可读取 gzip 或 zstd 样本。

## 结果

下界约为 0.01012619862671，上界约为 0.01012619866334。相对界宽约为 3.61743e-07%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0074 real "I012" --strict --solution "optimization_problem_sets/08_finance_business/Market-Informed-Robust-Portfolio-Selection_OR(UTD-24)_2025/solutions/real/I012/bounds.json"
```

输入文件 SHA-256 为 `d0a447bc28f704f57fb3d2a08bab102e679959991932a1a23411e3b2eb44d082`。
